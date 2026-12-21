"""Check an indexed, transferable borrow on the original covariant declarations."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import resource
import shutil
import tempfile
import time

import check as c
from indexed import change, section
from repros import closed, local, receiver, repeat

HERE = Path(__file__).resolve().parent
MODES = ("abort", "unwind")
CLIENT = "slot.rs"


def client(source):
    # Reuse the ordinary Loan, its Send and shortening rules, and the
    # exchange and pop clients. Replace the former forwarder with a view
    # carrying a hidden upper bound and a separate access lifetime.
    view = local.module(local.target(source), "view")
    pre = view[:view.index("unsafe fn forward")]
    callers = view[view.index("fn exchange"):]
    failure = section(callers, "on_unwind_ens thread_token(currentThread)", ";")
    adapter = (HERE / "covary.rs").read_text()
    c.require(adapter.count("// PUSH_VIEW") == 2, "Review borrowed view cleanup")
    adapter = adapter.replace("// PUSH_VIEW", failure.replace("view.ptr", "b.ptr"))
    adapter = change(adapter, "// PUSH_POINTER", failure.replace("view.ptr", "x"))
    step = "        //@ let_lft 'access = func_lft;"
    callers = change(callers, step, step + "\n        //@ name_borrow::<T, A>('a, t, x, lft_of_type::<A>());")
    callers = change(callers, "forward/*@::<T, A, 'access>@*/", "attach/*@::<'a, 'access, T, A>@*/")
    # The second path keeps the returned reference in the private Slot
    # already used by the deferred proof. Both paths use the same lender.
    deferred = (HERE / "deferred.rs").read_text()
    slot = deferred[deferred.index("// The only data field"):deferred.index("// Return a private handle")]
    reuse = (HERE / "repeat.rs").read_text()
    reuse = change(reuse, "// PUSH_LOAN", failure)
    reuse, branch = reuse.split("// EXACT_ADAPTER\n")[0].split("// EXCHANGE_BRANCH\n")
    c.require(callers.count("replacement: T)") == 3, "Review client signatures")
    callers = callers.replace("replacement: T)", "replacement: T, via_slot: bool, count: usize)")
    callers = change(callers, "values.original, values.popped)", "values.original, values.popped, via_slot, count)")
    callers = change(callers, "(child, value, replacement)", "(child, value, replacement, via_slot, count)")
    body = "    let x = view.ptr;\n    let mut input = Some(value);"
    callers = change(callers, body, branch + body)
    return pre + adapter + "\n" + slot + reuse + "\n" + callers


def stage(exact):
    c.prepare()
    source = Path("verified", closed.VEC)
    original = source.read_text()
    try:
        if not exact:
            source.write_text(closed.project_methods(original, "view"))
        c.project("verified", "view", c.SELECTED)
    finally:
        source.write_text(original)
    c.add_client_result("view")
    with Path("view/lib.rs").open("a") as out:
        out.write("\nmod slot;\n")
    code = client(original)
    if exact:
        code = repeat.exact_client(code)
    Path("view", CLIENT).write_text(code)
    c.audit_assumptions("view")
    for panic in MODES:
        tree = "view_" + panic
        shutil.copytree("view", tree)
        if panic == "abort":
            c.abort_outcomes(tree, (CLIENT, 1 if exact else 5))
        else:
            c.import_constant(tree)
        c.audit_assumptions(tree)
    # Compile a second copy with all the public production operations.
    # No proof-adapter safety qualifiers are needed in this Rust client.
    shutil.copytree("view", "production")
    for path in c.MODULES:
        shutil.copyfile(Path("original", path), Path("production", path))
    adapters = ("update_slot",) if exact else ("attach", "pass_child", "from_borrow")
    for fn in adapters:
        code = change(code, "unsafe fn " + fn, "fn " + fn)
    code, count = re.subn(r"unsafe \{ ((?:x\.vf_|update_slot::|attach/|pass_child/).*?) \}", r"\1", code)
    c.require((count, code.count("x.vf_")) == ((3, 2) if exact else (5, 3)), "Review private calls")
    code = code.replace("x.vf_", "x.")
    c.require("unsafe" not in c.indexed.GHOST.sub("", code), "Review unsafe client operation")
    Path("production", CLIENT).write_text(code)


def verify(panic, exact):
    tree = "view_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run(tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + "vf_" + name, safe=False)
    for name in ("Slot_send", "Slot_own_mono", "Loan_send", "Loan_own_mono", "change_value", "repeat_replace"):
        c.check_body(log, "slot::" + name, safe=True)
    for name in ("send_contents", "transfer_slot"):
        c.check_body(log, "slot::" + name, safe=False)
    print(tree, log.strip().splitlines()[-1])
    if exact:
        c.check_body(log, "slot::use_exact", safe=True)
        for name in ("update_slot", "take_prefix"):
            c.check_body(log, "slot::" + name, safe=False)
        return
    for name in ("existing", "Borrowed_own_mono", "Borrowed_send", "acquire",
                 "shorten", "deliver", "overlap", "exchange", "use_plain"):
        c.check_body(log, "slot::" + name, safe=True)
    for name in ("name_borrow", "read_index", "from_borrow", "attach", "pass_child",
                 "end_child", "recover"):
        c.check_body(log, "slot::" + name, safe=False)
    for name in ("defer_slot", "grant", "unwind_push", "unwind_pop"):
        c.check_body(log, "vec::" + name, safe=False)


def controls():
    # Changes are confined to ghost code. An assertion of true keeps
    # the line a syntactically complete annotation when deleting a step.
    for label, fn, command in (
        ("shorter_loan", "Borrowed_own_mono", "full_borrow_mono('a0, 'a1, named::<T, A>(t, v.ptr, upper));"),
        ("shorter_access", "Borrowed_own_mono", "lifetime_inclusion_trans('r1, 'r0, upper);"),
        ("send", "Borrowed_send", "send_contents::<T, A>(t0, t1, v.ptr);"),
        ("send_back", "Borrowed_send", "send_contents::<T, A>(t1, t0, v.ptr);"),
        ("shorten_body", "shorten", "lifetime_inclusion_trans('s, 'r, upper);"),
        ("restore", "read_index", "        open True();\n        close named::<T, A>(t, x, upper)();"),
        ("release", "existing", "read_index::<T, A>('a, t, view.ptr, upper);"),
        ("access", "deliver", "lifetime_inclusion_trans('r, upper, lft_of_type::<A>());"),
        ("issue", "deliver", "vec::grant::<T, A>('a, 'r, t, p);"),
        ("no_label", "exchange", "name_borrow::<T, A>('a, t, x, lft_of_type::<A>());"),
        ("parent", "use_plain", "end_child('a, local, receiver, q);"),
        ("cleanup", "recover", "vec::unwind_push(t, x, k, q/2);"),
    ):
        yield label, fn, command, "        open True();" if label == "restore" else "assert true;"
    index = "name_borrow::<T, A>('a, t, view.ptr, upper);"
    yield "widen", "existing", index, index + "\n    //@ assert lifetime_inclusion('a, upper) == true;"
    yield "open_header", "existing", index, index + "\n    //@ assert *view.ptr |-> _;"
    issue = "vec::grant::<T, A>('a, 'r, t, p);"
    yield "slot_alias", "deliver", issue, issue + "\n            //@ assert *x |-> _;"
    yield "long_slot", "deliver", issue, issue.replace("'r", "'a")
    both = "lifetime_inclusion('s, 'a) == true &*& lifetime_inclusion('s, 'r) == true"
    yield "no_outer", "overlap", both, "lifetime_inclusion('s, 'r) == true"
    yield "no_inner", "overlap", both, "lifetime_inclusion('s, 'a) == true"


def rustc_checks():
    # Build these witnesses only with rustc and the public methods.
    # Check that both components matter for Send, and neither of the
    # covariant lifetimes can be extended in general.
    dest = Path("rust_checks")
    shutil.copytree("production", dest)
    path = dest / CLIENT
    source = path.read_text() + """
fn needs_send<X: Send>() {}
fn can_send<'a, 'r, T: Send + 'a, A: Allocator + Send + 'a>() {
    needs_send::<Borrowed<'a, 'r, T, A>>();
}
fn common<'a: 's, 'r: 's, 's, T, A: Allocator>(view: Borrowed<'a, 'r, T, A>, v: T)
    -> Result<&'s mut T, T> { overlap(view, v) }
"""
    path.write_text(source)
    command = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib",
               "--emit=metadata", "--error-format=short", "lib.rs"]
    c.run("Rustc Send and common interval", command, cwd=dest)
    invalid = source + """
fn no_elem<'a, 'r, T: 'a, A: Allocator + Send + 'a>() {
    needs_send::<Borrowed<'a, 'r, T, A>>();
}
fn no_alloc<'a, 'r, T: Send + 'a, A: Allocator + 'a>() {
    needs_send::<Borrowed<'a, 'r, T, A>>();
}
fn widen_access<'a, 'r, T, A: Allocator>(v: Borrowed<'a, 'r, T, A>)
    -> Borrowed<'a, 'static, T, A> { v }
fn widen_outer<'a, 'r, T: 'static, A: Allocator + 'static>(v: Borrowed<'a, 'r, T, A>)
    -> Borrowed<'static, 'r, T, A> { v }
"""
    path.write_text(invalid)
    log = c.run("Rustc lifetime and Send controls", command, cwd=dest, negative=True)
    for ty in ("T", "A"):
        c.require(log.count(f"error[E0277]: `{ty}` cannot be sent between threads safely") == 1, log[-1500:])
    for life in ("'a", "'r"):
        c.require(log.count(f"lifetime may not live long enough: returning this value requires that `{life}` "
                            "must outlive `'static`") == 1, log[-1500:])
    c.require("aborting due to 4 previous errors" in log, log[-1500:])
    print("Rustc checked the common lifetime and Send bounds and rejected both extensions and missing bounds")


def variance(tree):
    dest = Path(tree + "_traits")
    shutil.copytree(tree, dest)
    expected = {
        CLIENT: ("struct Borrowed<'a, 'r, T, A: Allocator>", "['a: +, 'r: +, T: o, A: o]"),
        closed.VEC: ("pub struct Vec<T,", "[T: +, A: +]"),
        "raw_vec/mod.rs": ("pub(crate) struct RawVec<T,", "[T: +, A: +]"),
    }
    for path, (decl, _) in expected.items():
        p = dest / path
        p.write_text(change(p.read_text(), decl, "#[rustc_dump_variances]\n" + decl))
    log = c.run("Inspect Rust variance " + tree, ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(),
                "--crate-type=lib", "--emit=metadata", "--error-format=json", "lib.rs"], cwd=dest, negative=True)
    for line in log.splitlines():
        item = json.loads(line)
        if item["message"] == "aborting due to 3 previous errors":
            continue
        span, = item["spans"]
        decl, variance_text = expected.pop(span["file_name"])
        c.require(span["is_primary"] and span["text"][0]["text"].startswith(decl)
                  and item["level"] == "error" and item["message"] == variance_text, item["message"])
    c.require(not expected, "Missing variance diagnostics")
    print(tree, "Vec and RawVec covariant in T and A. Borrowed covariant in both lifetimes.")


def compare(panic, exact):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    actual = closed.rustc("view_" + panic, args)
    production = closed.rustc("production", args)
    c.check_constant(actual)
    for code in (production, actual):
        for op in (c.POP, c.PUSH):
            pattern = r"^fn vec::<impl at [^\n]+>::" + op + r"\(_1: &mut Vec<.*?^}"
            block, = re.findall(pattern, code, re.S | re.M)
            c.check_drop_edges(op, block, unwind=panic == "unwind")
            if code is actual:
                copy, = re.findall(pattern.replace("::" + op, "::vf_" + op), code, re.S | re.M)
                c.require(block == copy.replace("::vf_", "::"), "Private " + op + " changed MIR")
    # Match the entire MIR of each client against the safe public calls.
    # Also pin the normal drops to the Option locals used as move buffers.
    common = (
        ("change_value", ("core::mem::replace::<T>(", "core::mem::drop::<T>("), 2, ("previous", "input")),
        ("repeat_replace", ("change_value::<T, A>(", "core::mem::drop::<T>("), 1, ("pending", "pending")),
    )
    clients = (
        ("update_slot", ("repeat_replace::<T, A>(",), 1, ("pending",)),
        ("use_exact", ("::push_within_capacity(", "update_slot::<T, A>(", "::pop("), 2, ()),
    ) if exact else (
        ("acquire", ("::push_within_capacity(", "-> Result<Slot<"), 0, ()),
        ("from_borrow", ("_0 = Loan::<'_, T, A> { ptr: copy _1,",), 0, ()),
        ("existing", ("_0 = move _1;",), 0, ()),
        ("shorten", ("_0 = move _1;",), 0, ()),
        ("deliver", ("::push_within_capacity(", "-> Result<&mut T, T>"), 1, ("input",)),
        ("overlap", ("shorten::<'_, '_, '_, '_, T, A>(", "deliver::<'_, '_, T, A>("), 1, ("input",)),
        ("attach", ("overlap::<'_, '_, '_, T, A>(",), 1, ("input",)),
        ("exchange", ("attach::<'_, '_, T, A>(", "core::mem::replace::<T>(", "acquire::<T, A>(",
                      "repeat_replace::<T, A>("), 5, ("pending", "output", "output", "input", "supplied", "pending")),
        ("pass_child", ("exchange::<T, A>(",), 0, ()),
        ("use_plain", ("pass_child::<T, A>(", "::pop("), 4, ("unused", "output", "input")),
    )
    for name, calls, cleanup, normal in common + clients:
        head = "fn " + name + "("
        body = section(actual, head, "\n}")
        if name in ("deliver", "acquire", "use_exact"):
            body = change(body, "::vf_push_within_capacity(", "::push_within_capacity(")
        if name in ("use_plain", "use_exact"):
            body = change(body, "::vf_pop(", "::pop(")
        c.require(body == section(production, head, "\n}"), "Production caller differs in " + name)
        for call in calls:
            c.require(body.count(call) == 1, "Review " + call + " in " + name)
        if panic == "unwind":
            drops = re.findall(r"\(cleanup\): \{\s*drop\(.+?unwind terminate\(cleanup\)", body)
            c.require(len(drops) == cleanup, "Review cleanup in " + name)
            locals_ = re.findall(r"(?m)^        drop\((_\d+)\) -> .*?unwind(?: continue|: bb\d+)", body)
            c.require(body.count("drop(") == len(drops) + len(locals_) and len(locals_) == len(normal)
                      and all(f"debug {label} => {var};" in body for label, var in zip(normal, locals_)),
                      "Review normal drops in " + name)
    print(panic, "matched", len(common + clients), "clients to safe public calls and both copies to their methods")


def reject(test):
    label, fn, old, new = test
    c.mutate_ghost("view_unwind", label, CLIENT, (old, new))
    c.audit_assumptions(label)
    erased = [c.indexed.GHOST.sub("", Path(folder, CLIENT).read_text()).split() for folder in ("view_unwind", label)]
    c.require(erased[0] == erased[1], "Changed Rust body in " + label)
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"]
    log = c.run(label, cmd, negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    outer = "lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))"
    reason = {
        **repeat.REASONS,
        "shorter_loan": "full_borrow(lft_of('a1_typeid), slot::named(T_typeid, A_typeid, t,",
        "shorter_access": "Cannot prove lifetime_inclusion(lft_of('r1_typeid), upper)",
        "send": "slot::contents(T_typeid, A_typeid, t1, get_slot::Borrowed_ptr(v))()",
        "send_back": "slot::contents(T_typeid, A_typeid, t0, get_slot::Borrowed_ptr(v))()",
        "shorten_body": "Cannot prove lifetime_inclusion(lft_of('s_typeid), upper)",
        "restore": "slot::named(T_typeid, A_typeid, t, x, upper)()",
        "release": "full_borrow(lft_of('a_typeid), slot::contents(T_typeid, A_typeid, currentThread, get_slot::Loan_ptr(view)))",
        "no_label": "full_borrow(lft_of('a_typeid), slot::named(T_typeid, A_typeid, t, get_slot::Loan_ptr(view),",
        "issue": "full_borrow(lft_of('r_typeid), @(@(full_borrow_content(T_typeid), t), p))",
        "parent": "full_borrow(lft_of('a_typeid), receiver)",
        "access": "Cannot prove sizeof(T_typeid) = 0 || lifetime_inclusion(lft_of('r_typeid), lft_of_type(A_typeid))",
        "cleanup": "[q]lifetime_token(lifetime_intersection(parent, local))",
        "widen": "Cannot prove " + outer,
        "long_slot": "Cannot prove sizeof(T_typeid) = 0 || " + outer,
        "no_outer": "Cannot prove lifetime_inclusion(lft_of('s_typeid), lft_of('a_typeid))",
        "no_inner": "Cannot prove lifetime_inclusion(lft_of('s_typeid), lft_of('r_typeid))",
        "slot_alias": "points_to_<vec::Vec<T, A>>(get_slot::Borrowed_ptr(b), _)",
        "open_header": "points_to_<vec::Vec<T, A>>(get_slot::Loan_ptr(view), _)",
    }[label]
    if not reason.startswith("Cannot prove"):
        reason = "No matching heap chunks: " + reason
    c.require(reason in first and ": note: Verifying function 'slot::" + fn + "'" in log, log[:2300])
    print("Rejected", label, "in slot::" + fn)


def main(exact):
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage(exact)
    tests = list(repeat.extra(exact))
    if exact:
        repeat.isolate()
    else:
        tests.extend(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        checks = [pool.submit(compare, panic, exact) for panic in MODES]
        if not exact:
            checks.extend(pool.submit(variance, tree) for tree in ("production", "view_unwind"))
            checks.extend([pool.submit(rustc_checks), pool.submit(receiver.rustc_controls)])
        for check in checks:
            check.result()
        cases = [("view", panic) for panic in MODES]
        refinements = [pool.submit(closed.refine, case) for case in cases] if workers > 2 else []
        # The abort run verifies the scalar helper before the unwind run uses it.
        for panic in MODES:
            verify(panic, exact)
        if refinements:
            for check in refinements:
                check.result()
        else:
            list(pool.map(closed.refine, cases))
        list(pool.map(reject, tests))
    title = "Exact values" if exact else "Closed loans"
    print(f"{title} passed both proofs, both refinements and {len(tests)} full-crate negative proof checks.")


if __name__ == "__main__":
    start = time.monotonic()
    for exact in (False, True):
        print("Checking exact values" if exact else "Checking closed loans")
        with tempfile.TemporaryDirectory(prefix="vf-covary-") as work:
            os.chdir(work)
            main(exact)
            os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
