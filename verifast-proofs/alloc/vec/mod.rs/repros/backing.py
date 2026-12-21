"""Check the public prototypes with support tied to storage only when needed."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import resource
import shutil
import tempfile
import time

import check as c
from guarded import SLOT_CONDITION, nonzero_bound
from indexed import change, section
from repros import closed as cl

HERE = Path(__file__).parent.resolve()


def target(source):
    rules = (HERE / "backing.rs").read_text()
    i = rules.index("// Embed ordinary storage")
    marker = "// Only the prefix carries element ownership."
    code = change(source, marker, rules[:i] + marker)
    own = section(code, "pred<T, A> <Vec<T, A>>.own(t, v) =", ";")
    new = own[:-1] + " &*&\n    backing::<T>(alloc_id.lft, capacity)();\n\n" + rules[i:].rstrip()
    code = change(code, own, new)
    code = change(code, nonzero_bound(c.BOUND) + "\n", "")
    f = section(code, "lem lend_slot<T, A>", "\n}")
    g = change(f, "req " + SLOT_CONDITION + " &*&\n        close_full", "req close_full")
    g = change(
        g, "?capacity, len + 1) &*&", "?capacity, len + 1) &*&\n        backing::<T>(aid.lft, capacity)() &*&"
    )
    slot = "full_borrow_content_at_lft(aid.lft, t, slot)"
    g = change(
        g,
        "    let slot = base + len;",
        """    open backing::<T>(aid.lft, capacity)();
    open exists::<lifetime_t>(?r);
    open exists::<real>(?f);
    let slot = base + len;""",
    )
    g = change(
        g,
        f"produce_lem_ptr_chunk restore_full_borrow_(Rest, {slot},",
        f"""let guard = support::<T>(aid.lft, capacity, r, f);
        close sep({slot}, guard)();
        produce_lem_ptr_chunk restore_full_borrow_(Rest, sep({slot}, guard),""",
    )
    g = change(
        g,
        "open Rest();",
        f"""open Rest();
            open sep({slot}, guard)();
            close exists(f);
            close exists(r);
            close backing::<T>(aid.lft, capacity)();""",
    )
    g = change(
        g,
        section(g, "    if std::mem::size_of::<T>() == 0 {", "\n}"),
        """    activate_slot(k, aid.lft, capacity, r, f, t, slot);
}""",
    )
    g = change(
        g,
        section(g, "close array_at_lft(aid.lft, slot + 1, 0, nil);", "array_at_lft_join(base);"),
        "append_slot(aid.lft, base, len);",
    )
    code = change(code, f, g)
    c.require(cl.GHOST.sub("", source) == cl.GHOST.sub("", code), "changed Rust")
    return code


def exact_view(exact):
    # Reuse the main functional proof with ordinary contents under a
    # transparent view. Its body has the same operations as use_ordinary.
    proof = exact[exact.index("pub(crate) fn round_trip") :]
    proof = change(proof, "pub(crate) fn round_trip", "fn use_exact")
    proof = change(proof, "x: &'a mut Vec<T, A>", "view: Loan<'a, T, A>")
    head, tail = proof.split("safety_proof {")
    head = re.sub(r"\bx\b", "view.ptr", head)
    intro = section(tail, "    let receiver =", "    open <vec::Vec<T, A>>.own(t, ?init);")
    tail = change(
        tail,
        intro,
        """    let x = view.ptr;
    open <Loan<'a, T, A>>.own(t, view);
    let receiver = contents::<T, A>(t, x);
    open_full_borrow(_q_a, 'a, receiver);
    open contents::<T, A>(t, x)();
    assert *x |-> ?init;""",
    )
    tail = change(tail, "    open_points_to(&(*x).buf);\n    close_points_to(x);\n", "")
    restore = section(tail, "    assert *x |-> ?last;", "    close Vec_full_borrow_content::<T, A>(t, x)();")
    tail = change(tail, restore, "    close contents::<T, A>(t, x)();")
    tail = change(tail, "    match x.push", "    let x = view.ptr;\n    match x.push")
    return head + "safety_proof {" + tail


def client():
    exact = (c.HERE / "round_trip.rs").read_text()
    pre = section(exact, "use crate::alloc", "//@ use vec::{Vec, Vec_full_borrow_content};")
    pre = change(
        pre,
        "//@ use vec::{Vec, Vec_full_borrow_content};",
        "//@ use vec::Vec;\nuse core::marker::PhantomData;",
    )
    view = cl.direct.ordinary_view()
    view = change(view, section(view, "lem finish<T, A>", "\n}"), "")
    frame = section(exact, "pred_ctor tracked_slot", "@*/")
    failure = section(exact, "on_unwind_ens", ";")
    failure = failure.replace("on_unwind_ens ", "on_unwind_ens [q]lifetime_token('a) &*& ")
    failure = (
        failure.replace("header == x", "header == view.ptr")
        .replace("header, x,", "header, view.ptr,")
        .replace("(*x |->", "(*view.ptr |->")
    )
    failure = change(failure, "prefix == append(xs, [replacement])", "take(n, prefix) == xs")
    cleanup = section(exact, "assert Vec(t, ?v0,", "            }\n        }").removesuffix("\n        }")
    restoration = section(
        exact, "//@ close array_at_lft(id.lft, p + (n + 1), 0, nil);", "//@ foreach_append(xs, [next]);"
    )
    body = (HERE / "supported.rs").read_text()
    for mark, clause in (("RESTORE", restoration), ("FAILURE", failure), ("CLEANUP", cleanup)):
        body = change(body, mark, clause)
    combined = pre + "\n" + view + "\n/*@\n" + frame + "\n\n" + body + "\n" + exact_view(exact)

    singleton = section(restoration, "//@ close array_at_lft", "//@ array_at_lft_join(p);")
    c.require(combined.count(singleton) == 2, "Review slot reassembly in both clients")
    return combined.replace(singleton, "//@ vec::append_slot(id.lft, p, n);")


MODES = ("backed", "view")
CLIENT = "supported.rs"


def build(mode):
    source = Path("verified", cl.VEC)
    before = source.read_text()
    code = target(before)
    root = Path(mode)
    lib = root / "lib.rs"
    body = client()
    if mode == "view":
        try:
            source.write_text(code)
            c.project("verified", mode, c.SELECTED)
        finally:
            source.write_text(before)
        c.add_client_result(mode)
        for op in ("push_within_capacity(value)", "pop()"):
            c.require(body.count("x." + op) == 2, "Review the two callers")
            body = body.replace("x." + op, "unsafe { x.vf_" + op + " }")
    else:
        c.fixed_parameters("verified", mode, clients=False)
        (root / cl.VEC).write_text(code)
        trip = root / "round_trip.rs"
        text = trip.read_text()
        trip.write_text(
            change(
                text,
                section(
                    text, "//@ close array_at_lft(id.lft, p + (n + 1), 0, nil);", "//@ array_at_lft_join(p);"
                ),
                "//@ vec::append_slot(id.lft, p, n);",
            )
        )
        lib.write_text(change(lib.read_text(), "mod reborrow;", ""))
        (root / "reborrow.rs").unlink()
    (root / CLIENT).write_text(body)
    with lib.open("a") as out:
        out.write("\nmod supported;\n")
    c.audit_assumptions(mode)


def stage():
    c.prepare()
    shutil.copytree("original", "production")
    c.add_client_result("production")
    with Path("production/lib.rs").open("a") as out:
        out.write("\nmod supported;\n")
    Path("production", CLIENT).write_text(client())
    for mode in MODES:
        build(mode)
        for panic in ("abort", "unwind"):
            tree = mode + "_" + panic
            shutil.copytree(mode, tree)
            if panic == "abort":
                modules = [] if mode == "view" else [(cl.VEC, 4), ("raw_vec/mod.rs", 3), ("round_trip.rs", 1)]
                c.abort_outcomes(tree, (CLIENT, 2), *modules)
            else:
                c.import_constant(tree)
            c.audit_assumptions(tree)


def verify(case):
    mode, panic = case
    private = mode == "view"
    tree = mode + "_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [str(cl.BIN / "verifast"), "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run("Proof " + tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + ("vf_" if private else "") + name, safe=not private)
    for fn in ("use_ordinary", "use_exact", "Loan_send", "Loan_own_mono"):
        c.check_body(log, "supported::" + fn, safe=True)
    for fn in (
        "supported::from_borrow",
        "vec::activate_slot",
        "vec::append_slot",
        "vec::lend_zst",
        "vec::retire_last",
    ):
        c.check_body(log, fn, safe=False)
    if not private:
        for fn in ("vec::plain_owner", "vec::scoped_owner", "vec::lend_slot"):
            c.check_body(log, fn, safe=False)
        c.check_body(log, "round_trip::round_trip", safe=True)
    print(tree, "verified both targets, accessors, ordinary view, exact values and restoration")
    print(tree, log.strip().splitlines()[-1])


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    baseline = cl.rustc("production", args)
    reference = section(baseline, "fn use_ordinary(", "\n}")
    for op in ("::push_within_capacity(", "core::mem::replace::<T>(", "::pop("):
        c.require(reference.count(op) == 1, "Review " + op)
    if panic == "unwind":
        drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", reference)
        c.require(
            len(drops) == 2
            and "debug original => " + drops[0] + ";" in reference
            and "debug replacement => " + drops[1] + ";" in reference,
            "Review cleanup drops",
        )
    for mode in ("production", *MODES):
        code = baseline if mode == "production" else cl.rustc(mode + "_" + panic, args)
        if mode != "production":
            c.check_constant(code)
        for name in ("use_ordinary", "use_exact"):
            head = "fn " + name + "("
            body = section(code, head, "\n}").replace(head, "fn use_ordinary(")
            if mode == "view":
                for op in (c.POP, c.PUSH):
                    body = change(body, "::vf_" + op + "(", "::" + op + "(")
            c.require(body == reference, "Client MIR changed for " + name + " in " + mode)
        if mode == "view":
            for op in (c.POP, c.PUSH):
                pattern = r"^fn vec::<impl at [^\n]+>::(vf_)?" + op + r"\(_1: &mut Vec<.*?^}"
                public, private = [m[0] for m in re.finditer(pattern, code, re.S | re.M)]
                c.require(public == private.replace("::vf_", "::"), "Private MIR changed for " + op)
    print("Both proof clients match production and each other in", panic)


def controls():
    def rule(label, fn, old, new, diagnostic, location):
        return label, "backed", cl.VEC, old, new, "vec::" + fn, diagnostic, location

    missing = "No matching heap chunks: "
    condition = "if cap == 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, storage) {"
    ordinary = "close support::<T>(id.lft, cap, 'static, 1/2)();"
    static = "Cannot prove lifetime_inclusion(lft_of('static_typeid), get_std::alloc::alloc_id_t_lft(id))"
    for label, term, error in (
        ("empty_storage", "cap == 0 || ", static),
        ("zero_size", "std::mem::size_of::<T>() == 0 || ", static),
        (
            "static_storage",
            " || lifetime_inclusion('static, storage)",
            missing + "[1/2]lifetime_token(lft_of('static_typeid))",
        ),
    ):
        yield rule(label, "plain_owner", condition, change(condition, term, ""), error, ordinary)
    prop = "0 < f &*& f <= 1 &*& lifetime_inclusion(r, storage) == true &*& [f]lifetime_token(r)"
    active = "activate_slot"
    trans = "lifetime_inclusion_trans(k, r, storage);"
    yield rule(
        "no_token",
        active,
        prop,
        prop.split(" &*& [f]")[0],
        missing + "[f]lifetime_token(r)",
        "close lifetime_token_(f, r)();",
    )
    yield rule(
        "no_coverage",
        active,
        prop,
        change(prop, "lifetime_inclusion(r, storage) == true &*& ", ""),
        "Cannot prove lifetime_inclusion(r, storage)",
        trans,
    )
    yield rule(
        "no_fraction",
        active,
        "frac_borrow_lft_incl(k, f, r);",
        "",
        "Cannot prove lifetime_inclusion(k, r)",
        trans,
    )
    yield rule(
        "no_transitivity",
        active,
        trans,
        "",
        "Cannot prove lifetime_inclusion(k, storage)",
        "full_borrow_at_lft_to_full_borrow(k, storage, t, p);",
    )
    yield rule(
        "no_zero_conversion",
        active,
        "lend_zst(k, storage, t, p);",
        "",
        missing + "full_borrow(k, @(@(full_borrow_content",
        "ens [q]lifetime_token(k)",
    )
    give = "activate_slot(k, aid.lft, capacity, r, f, t, slot);"
    claim = "assert lifetime_inclusion(k, lft_of_type::<A>()) == true;"
    yield rule(
        "extra_allocator",
        "lend_slot",
        give,
        give
        + "\n    if std::mem::size_of::<T>() != 0 && !lifetime_inclusion('static, aid.lft) { "
        + claim
        + " }",
        "Cannot prove lifetime_inclusion(k, lft_of_type(A_typeid))",
        claim,
    )
    pair = "close exists(f);\n            close exists(r);"
    yield rule(
        "wrong_fraction",
        "lend_slot",
        pair,
        change(pair, "(f)", "(f/2)"),
        "capacity, r, (f * 1/2))()",
        "close backing::<T>(aid.lft, capacity)();",
    )
    # Without the separation, same-address arrays may be picked up in
    # reverse order in the explicit zero-size branch.
    wrap = section((HERE / "backing.rs").read_text(), "        close Prefix();", "        open Prefix();")
    unwrapped = wrap.removeprefix("        close Prefix();\n").removesuffix("\n        open Prefix();")
    yield rule(
        "unordered",
        "append_slot",
        wrap,
        unwrapped,
        "Cannot prove append(cons(item, nil), xs) == append(xs, cons(item, nil))",
        "ens array_at_lft(storage, p, n + 1, append(xs, [item]));",
    )
    yield rule(
        "prepend",
        "append_slot",
        "append(xs, [item]));",
        "append([item], xs));",
        "Cannot prove append(xs, cons(item, nil)) == append(cons(item, nil), xs)",
        "append([item], xs));",
    )

    def caller(label, old, new, diagnostic, location, fn="use_ordinary"):
        return label, "view", CLIENT, old, new, "supported::" + fn, diagnostic, location

    entry = "close vec::support::<T>(id.lft, cap, func_lft, 1/2)();"
    release = entry.replace("close ", "open ")
    loan = "vec::activate_slot(k, id.lft, cap, func_lft, 1/2, t, slot);"
    yield caller(
        "no_call_bound",
        "lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);",
        "assert true;",
        "Cannot prove lifetime_inclusion(func_lft, get_std::alloc::alloc_id_t_lft(id))",
        entry,
    )
    claim = "assert lifetime_inclusion('a, id.lft) == true;"
    yield caller(
        "parent_bound",
        loan,
        loan
        + "\n            //@ if std::mem::size_of::<T>() != 0 && !lifetime_inclusion('static, id.lft) { "
        + claim
        + " }",
        "Cannot prove lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id))",
        claim,
    )
    yield caller(
        "early_header",
        loan,
        loan + "\n            //@ assert *x |-> _;",
        missing + "points_to_<vec::Vec<T, A>>",
        "assert *x |-> _;",
    )
    yield caller(
        "wrong_support", loan, loan.replace("1/2", "1/4"), "cap, func_lft, 1/4)))", loan.replace("1/2", "1/4")
    )
    yield caller(
        "no_slot",
        loan,
        "assert true;",
        missing + "full_borrow(lifetime_intersection(",
        "open_full_borrow(q, k, <T>.full_borrow_content(t, slot));",
    )
    yield caller(
        "live_child",
        "close_lifetime_intersection_dead_token(local, 'a);",
        "assert true;",
        missing + "[_]lifetime_dead_token(lifetime_intersection(",
        "borrow_end(k, sep(frame, sep(cell, b)));",
    )
    yield caller(
        "withhold",
        release,
        release
        + "\n            //@ if std::mem::size_of::<T>() != 0 && !lifetime_inclusion('static, id.lft) { leak [1/2]lifetime_token(func_lft); }",
        missing + "lifetime_token(func_lft)",
        "assert lifetime_token(func_lft);",
    )
    yield caller(
        "stale",
        "ghost_cell_mutate(key, next);",
        "assert true;",
        "Cannot prove item == replacement",
        "close tracked_slot::<T>(t, id.lft, slot, key)();",
        "use_exact",
    )

    # Reject claims that would silently exclude valid boundary states.
    # These are symbolic path checks, not construction proofs.
    full = "close <std::option::Option<T>>.own(currentThread, Option::Some(replacement));"
    recovered = "assert lifetime_token(func_lft);"
    sized = "std::mem::size_of::<T>() != 0"
    below_max = sized + " || n + 1 < usize::MAX"
    for label, anchor, claim in (
        ("empty", full, "cap > 0"),
        ("full_zst", full, sized + " || n < usize::MAX"),
        ("max_zst", loan, below_max),
        ("max_return", recovered, below_max),
        ("first_nonzero", recovered, "n != 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft)"),
    ):
        check = "assert " + claim + ";"
        yield caller(label, anchor, anchor + "\n            //@ " + check, "Assertion might not hold.", check)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    print("Both storage checks run without -allow_assume. The public proof uses conditional backing.")
    cases = [(m, p) for m in MODES for p in ("abort", "unwind")]
    mutants = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, ("abort", "unwind")))
        for panic in ("abort", "unwind"):
            # Check the scalar helper before any proof imports its contract.
            list(pool.map(verify, [(m, panic) for m in MODES]))
        list(pool.map(cl.refine, cases))
        list(pool.map(cl.reject, mutants))
    print(
        f"Backing checks passed. {len(cases)} proofs, {len(cases)} refinements and {len(mutants)} expected failures."
    )


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-backing-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
