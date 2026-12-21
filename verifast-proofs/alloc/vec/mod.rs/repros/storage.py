"""Check the direct array proof and its caller on an ordinary borrowed Vec."""
import os
from pathlib import Path
import re
import shutil
import tempfile

import check as c
from functional import GHOST
from guarded import SLOT_CONDITION, nonzero_bound
from indexed import change, section
from repros.modular import clause

HERE = Path(__file__).resolve().parent
VEC = "vec/mod.rs"
CLIENT = "round_trip.rs"
TOOL = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")


def direct(source):
    # The caller opened the buffer as a whole. Project the storage predicates
    # consistently in the contracts, bodies, inverses and client proofs.
    text = re.sub(r"(array|points_to)_at_lft(_?)\((?:(?:id|aid|old_id|alloc_id)\.lft|k|_), ",
                  r"\1\2(", source)
    text = text.replace("array_at_lft_join(", "array_join(").replace("array_at_lft_split(", "array_split(")
    text = text.replace("retire_last<T>(t: thread_id_t, k: lifetime_t,", "retire_last<T>(t: thread_id_t,")
    text = re.sub(r"retire_last\((\w+), \w+\.lft, ", r"retire_last(\1, ", text)
    text = text.replace("tracked_slot<T>(t: thread_id_t, k: lifetime_t,", "tracked_slot<T>(t: thread_id_t,")
    text = text.replace("(t, id.lft, slot, key)", "(t, slot, key)")
    # Leave blank lines for the individual opens and closes. This
    # keeps source locations of the enclosing impl blocks unchanged in MIR.
    omit = (r"open_points_to_at_lft_?|close_points_to_at_lft|points_to_at_lft_inv|"
            r"let q = lifetime_token_trade|lifetime_token_trade_back|"
            r"lifetime_inclusion_trans\((?:func_lft|k), .*?(?:id\.lft|lft_of_type)|"
            r"let ka = lft_of_type|let part = lend_allocator|recover_allocator")
    text = re.sub(r"//@ (?:" + omit + r").*", "", text)
    c.require("_at_lft" not in text,
              "Review lifetime conversions in direct storage proof")
    return text


def project_vec(source):
    own = "pred<T, A> <Vec<T, A>>.own(t, v)"
    ordinary = change(section(source, own, ";"), own, "pred ordinary<T, A>(t: thread_id_t, v: Vec<T, A>)")
    # The scoped proof already has direct slot permissions. Remove the
    # lifetime conversions but retain line numbers for the MIR comparison.
    def blank(text, start, end):
        block = section(text, start, end)
        return change(text, block, "\n" * block.count("\n"))

    body = blank(source, "// An inhabited zero-sized slot", "full_borrow_at_lft_to_full_borrow(k, k, t, p);\n}")
    scope = nonzero_bound(c.BOUND)
    body = change(body, scope, "\n" * scope.count("\n"))
    body = change(body, "// Only a nonempty byte representation needs the storage lifetime.", "")
    body = change(body, f"req {SLOT_CONDITION} &*&", "req")
    body = change(body, "close full_borrow_content_at_lft::<T>(aid.lft, t, slot)();",
                  "close_full_borrow_content(t, slot);")
    body = change(body, "open full_borrow_content_at_lft::<T>(aid.lft, t, slot)();",
                  "open_full_borrow_content(t, slot);")
    body = change(body, "full_borrow_content_at_lft(aid.lft, t, slot)", "<T>.full_borrow_content(t, slot)")
    body = blank(body, "if std::mem::size_of::<T>() == 0 {\n        lend_zst(k, aid.lft, t, slot);",
                 "full_borrow_at_lft_to_full_borrow(k, aid.lft, t, slot);\n    }")
    # Direct points_to has no points_to_at_lft_inv. Derive alignment
    # from the allocation layout and the number of preceding elements.
    body = change(body, "points_to_at_lft_inv(p + (n - 1));",
                  "{ std::alloc::Layout_inv(Layout::new::<T>()); size_align::<T>(); "
                  "aligned_offset(take(n - 1, xs), p as usize, std::mem::size_of::<T>(), std::mem::align_of::<T>()); }")
    code = direct(body)
    c.require(GHOST.sub("", source) == GHOST.sub("", code), "Executable Vec changed")
    return code + "\n" + change((HERE / "storage.rs").read_text(), "ORDINARY", ordinary)


def adapter(client):
    # Reuse the external answer type from the indexed caller. Preserve the
    # safe client's clauses, including both unwind cases and all exact values.
    answer = section((HERE / "through.rs").read_text(), "pub struct Answer", "\n}\n\nlem enter")
    answer = answer.removesuffix("\n\nlem enter") + "\n@*/\n"
    proof = (HERE / "storage_adapter.rs").read_text()
    spec = section(client, "/*@\nreq thread_token", ";\n@*/\n/*@\nsafety_proof").removesuffix("\n/*@\nsafety_proof")
    spec = change(change(spec, "result.original", "result.pair.original"), "result.popped", "result.pair.popped")
    for name, keyword in (("PRE", "req"), ("POST", "ens"), ("UNWIND", "on_unwind_ens")):
        assertion = clause(spec, keyword).replace("currentThread", "t")
        if name == "PRE":
            assertion = change(assertion, "*x |-> ?v", "*x |-> v").removesuffix(";")
        proof = change(proof, "INTERNAL_" + name, re.sub(r"\bresult\b", "out", assertion))

    safety = section(client, "/*@\nsafety_proof", "@*/")
    safety = change(safety, "pair.popped", "pair.pair.popped")
    safety = change(safety, ".own(t, pair);", ".own(t, pair.pair);\n            close <round_trip::Answer<T>>.own(t, pair);")
    return answer + change(change(proof, "// FUNCTIONAL", spec), "// SAFETY", safety)


def stage():
    print("Staging both direct storage proofs without -allow_assume")
    c.fixed_parameters("verified", "provider", clients=False)
    root = Path("provider")
    path = root / VEC
    path.write_text(project_vec(path.read_text()))
    for name in (CLIENT, "reborrow.rs"):
        path = root / name
        original = path.read_text()
        code = direct(original)
        c.require(GHOST.sub("", original) == GHOST.sub("", code), "Executable client changed")
        if name == CLIENT:
            code += "\n" + adapter(code)
        path.write_text(code)
    lib = root / "lib.rs"
    source = lib.read_text()
    for name in ("round_trip", "returned"):
        source = change(source, f"\nmod {name};", f'\n#[unstable(feature = "proofs", issue = "none")]\npub mod {name};')
    lib.write_text(source)
    c.audit_assumptions("provider")
    shutil.copytree(root, "direct")
    c.abort_outcomes("direct", ("raw_vec/mod.rs", 3), (VEC, 4), ("reborrow.rs", 1), (CLIENT, 2))
    c.import_constant("provider")
    for tree in ("direct", "provider"):
        c.audit_assumptions(tree)


def interface():
    # Keep ordinary opaque and distinct from the direct Vec type predicate.
    # Export only the external sides of the three checked entailments.
    code = Path("provider", CLIENT).read_text()
    ordinary = section(Path("provider", VEC).read_text(), "pred ordinary<T, A>", ") =").removesuffix(" =")
    ordinary = change(ordinary, "v: Vec", "v: vec::Vec")
    answer = section(code, "fix answer<T>", " {").removesuffix(" {")
    through = section(code, "pub fn through", "-> Answer<T>")
    through = change(through, "pub fn through<'a, T, A: Allocator>", "fn through<T, A, 'a>")
    through = change(through, "&'a mut Vec<", "&'a mut vec::Vec<")

    def exported(lemma, keyword):
        text = section(code, "lem " + lemma + "<", "\n{")
        term = re.sub(r"\bt\b", "currentThread", clause(text, keyword))
        return re.sub(r"\bout\b", "result", term)

    spec = f"""mod vec {{
    struct Vec<T, A>;
    //@ {ordinary};
}}
mod round_trip {{
    struct Answer<T>;
    //@ {answer};
    {through};
    /*@
    req {exported("enter", "req")}
    @*/
    /*@
    ens {exported("success", "ens")}
    @*/
    /*@
    on_unwind_ens {exported("failure", "ens")}
    @*/
}}
"""
    return re.sub(r"\b(vec|round_trip)::", r"provider::\1::", spec)


def verify_provider(tree, flags, args):
    c.require(c.mir(tree, args) == c.mir("proof", args), "Selected MIR changed in " + tree)
    cmd = [TOOL, "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run("Direct storage " + ("abort" if tree == "direct" else "unwind"), cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if tree == "direct":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + name, safe=True)
    for name in ("reborrow::safe_reborrow", "round_trip::round_trip", "round_trip::through"):
        c.check_body(log, name, safe=True)
    for name in ("vec::split_at_prefix", "vec::activate", "vec::release", "vec::lend_slot",
                 "vec::retire_last", "round_trip::enter", "round_trip::success", "round_trip::failure"):
        c.check_body(log, name, safe=False)
    print("Both public targets, nine accessors, safety proofs, storage conversions and clients checked")
    print(log.strip().splitlines()[-1])
    return cmd


def reject(label, cmd, fn, diagnostic, location):
    log = c.run(label, cmd, negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require(diagnostic in error and location in log and f": note: Verifying function '{fn}'" in log,
              log[-3000:])
    print(error)


def client():
    header = Path("provider.rsspec")
    spec = interface()
    header.write_text(spec)
    caller = (HERE / "storage_client.rs").read_text()
    c.require(not re.search(r"\bassume(?:_correct)?\b", caller + spec), "Review consumer assumptions")
    Path("client.rs").write_text(caller)
    rustc = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib"]
    c.run("Provider metadata", [*rustc, "--crate-name", "provider", "--emit=metadata", "provider/lib.rs"])
    link = "provider=libprovider.rmeta"
    c.run("Caller MIR", [*rustc, "--extern", link, "--emit=mir", "client.rs"])
    body = section(Path("client.mir").read_text(), "fn again(", "\n}")
    first, = re.findall(r"debug first => (_\d+);", body)
    c.require(body.count("borrowed::<T, A>(") == 2 and body.count(f"drop({first})") == 2 and
              re.search(rf"\(cleanup\): \{{\s*drop\({first}\)", body), "Expected two uses and both drops")

    cmd = [TOOL, "-verbose", "1", "-extern_spec", "provider=provider.rsspec",
           "-rustc_args", c.UNWIND_ARGS + " --extern " + link, "client.rs"]
    log = c.run("Repeated borrow with unwind", cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    c.check_body(log, "Access_own_mono", safe=True)
    for name, count in (("run", 2), ("borrowed", 2), ("again", 8)):
        c.check_body(log, name, safe=name == "run")
        trace = log.partition(f"Verifying function '{name}'")[2].split("Verifying function '", 1)[0]
        c.require(trace.count("Executing return statement") == count, "Review exits of " + name)
    print(log.strip().splitlines()[-1])

    ordinary = " &*& provider::vec::ordinary(currentThread, after)"
    missing = "No matching heap chunks: provider::vec::ordinary<T, A>"
    for label, old, new, diagnostic, location in (
        ("Lost call token on unwind", "on_unwind_ens [1/2]lifetime_token(k) &*&", "on_unwind_ens",
         "No matching heap chunks: lifetime_token(func_lft)", "fn run<'a"),
        ("Lost storage on return", ordinary + " &*&", " &*&", missing, "ens thread_token(currentThread) &*& *view.ptr |-> ?w"),
        ("Lost storage on unwind", ordinary + ";", ";", missing, "on_unwind_ens thread_token(currentThread)"),
        ("Swapped answer", "answer(value, replacement)", "answer(replacement, value)",
         "Cannot prove condition.", "result == provider::round_trip::answer(value, replacement)"),
    ):
        header.write_text(change(spec, old, new))
        reject(label, cmd, "run", diagnostic, location)
    header.write_text(spec)


def mutations(cmd):
    # Recheck the provider in isolation. No mutated contract is ever
    # published to the positive caller. Test the direct arrays at usize::MAX.
    def mutate(path, old, new, label, fn, diagnostic, location):
        source = Path("provider", path)
        original = source.read_text()
        source.write_text(change(original, old, new))
        reject(label, cmd, fn, diagnostic, location)
        source.write_text(original)

    mutate(VEC, "lifetime_token_trade_back(q, backing);", "", "Missing repayment", "vec::release",
           "No matching heap chunks: [1/2]lifetime_token(k)", "ens [1/2]lifetime_token(k)")
    mutate(CLIENT, "vec::retire_last(t, p, len, cap);", "", "Missing retirement", "round_trip::failure",
           "No matching heap chunks: array<T>(p, n, _)", "vec::release(k, id.lft, p, n, cap);")
    mutate(CLIENT, "if h == 1 { spare } else { cons(some(replacement), tail(spare)) }", "spare",
           "Stale spare bits", "round_trip::failure", "Cannot prove cons(some(", "== spare")
    for method, anchor, claim in ((c.POP, "                Some(last)", "n < usize::MAX"),
                                  (c.PUSH, "        Ok(unsafe { &mut *end })", "n + 1 < usize::MAX")):
        assertion = "//@ assert std::mem::size_of::<T>() != 0 || " + claim + ";"
        mutate(VEC, anchor, "        " + assertion + "\n" + anchor, "Maximum ZST " + method,
               c.VEC + method, "Assertion might not hold. (Cannot prove !(sizeof(T_typeid) = 0)", assertion)


def check():
    stage()
    verify_provider("direct", c.ABORT, c.ARGS)
    cmd = verify_provider("provider", c.UNWIND, c.UNWIND_ARGS)
    client()
    mutations(cmd)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        c.prepare()
        check()
        os.chdir(c.HERE)
