"""Check the ordinary lender and the public slot loan in one Rust crate."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import resource
import shutil
import tempfile
import time

import check as c
from indexed import change, section
from repros import closed, forward
from repros.modular import clause
from repros.returning import erase

HERE = Path(__file__).resolve().parent
HEADER = "lend.rsspec"
SLOT = "slot.rs"
MODES = ("abort", "unwind")


def variants(base):
    # Keep run, its cleanup lemma and ordinary. The old two-crate
    # bridge is replaced by the checked lend prototype.
    shared = base.split("// Borrow half the call token in two trades.")[0].rstrip() + "\n@*/\n\n"
    c.require("lem enter<" not in shared and "pred ordinary<" in shared, "Review forward.rs")
    unwind = clause(shared.split("pub fn run")[1], "on_unwind_ens")
    unwind = unwind.removeprefix("thread_token(currentThread) &*&").rstrip(";")
    unwind = re.sub(r"\bx\b", "(p as *Vec<T, A>)", unwind)
    code = change((HERE / "lend.rs").read_text(), "FAILURE", unwind.strip())
    prefix, callers = code.split("// CALLER")
    helpers, method = prefix.split("unsafe fn lend")
    implem = shared + helpers + "unsafe fn lend" + method + erase(callers)
    client = shared + helpers + "unsafe fn lend" + erase(method) + callers
    c.require(erase(implem) == erase(client), "Different Rust sources")
    return implem, client


def stage():
    c.prepare()
    forward.stage()
    shutil.copyfile(HERE / HEADER, HEADER)
    impl, calls = variants(Path("provider", SLOT).read_text())
    Path("production", SLOT).write_text(impl)
    for panic in MODES:
        for mode, code, count in (("forward", impl, 4), ("caller", calls, 5)):
            tree = mode + "_" + panic
            if mode == "caller":
                shutil.copytree("forward_" + panic, tree)
            Path(tree, SLOT).write_text(code)
            if panic == "abort":
                c.abort_outcomes(tree, (SLOT, count))
            c.audit_assumptions(tree)
        left, right = (Path(t + "_" + panic, SLOT).read_text() for t in ("forward", "caller"))
        c.require(erase(left) == erase(right), "Different executable Rust in " + panic)


def command(tree, panic, header=HEADER, verbose=True):
    flags = c.ABORT if panic == "abort" else c.UNWIND
    return [forward.TOOL, "-skip_specless_fns", *(["-verbose", "1"] if verbose else []),
            "-extern_spec", "slot=" + header, *flags, tree + "/lib.rs"]


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    code = closed.rustc("forward_" + panic, args)
    c.require(code == closed.rustc("caller_" + panic, args), "Different MIR across passes")
    production = closed.rustc("production", args)
    c.check_constant(code)

    def body(mir, fn):
        return section(mir, "fn " + fn + "(", "\n}")

    for fn in ("slot::forward", "run", "recast", "discard", "lend", "borrow_once", "twice"):
        c.require(body(code, fn) == body(production, fn), "Unexpected MIR for " + fn)
    for fn, op, count in (
        ("twice", "borrow_once::<T, A>(", 2),
        ("borrow_once", "lend::<'_, T, A, Vec<T, A>>(", 1),
        ("lend", "recast::<V, Vec<T, A>, T>(", 1),
        ("lend", "run::<T, A>(", 1),
        ("lend", "discard::<Answer<T>>(", 1),
        ("slot::forward", "::push_within_capacity(", 1),
        ("run", "slot::forward::<T, A>(", 1),
        ("run", "core::mem::replace::<T>(", 1),
        ("run", "::pop(", 1),
        ("discard", "Option::<U>::take(", 1),
        ("discard", "Option::<U>::unwrap(", 1),
        ("discard", "core::mem::drop::<U>(", 1),
    ):
        c.require(body(code, fn).count(op) == count, "Review " + op + " in " + fn)
    if panic == "unwind":
        for fn, expected in (("twice", ["d", "c"]), ("borrow_once", ["input"])):
            text = body(code, fn)
            names = {local: name for name, local in re.findall(r"debug (\w+) => (_\d+);", text)}
            drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", text)
            c.require([names.get(local) for local in drops] == expected, "Review cleanup in " + fn)
        c.require(len(re.findall(r"\(cleanup\): \{\s*drop\(", body(code, "run"))) == 5,
                  "Review cleanup in run")
        # Ask rustc separately about the same parent bound that the
        # whole mutation below requests from the functional proof.
        shutil.copytree("production", "witness")
        path = Path("witness", SLOT)
        start = "    let mut input = Some(Returned { original: value, popped: replacement });"
        witness = "    fn within<'k, B: 'k>() {} within::<'b, A>;"
        path.write_text(change(path.read_text(), start, witness + "\n" + start))
        checked = closed.rustc("witness", args)
        for fn in ("borrow_once", "twice", "run", "lend", "slot::forward"):
            c.require(body(checked, fn) == body(production, fn), "Bound witness changed MIR for " + fn)
        path.write_text(change(path.read_text(), witness, witness.replace("::<'b,", "::<'static,")))
        log = c.run("Static allocator", ["rustc", "+nightly-2026-09-25", *args.split(), "--crate-type=lib",
                                        "--emit=metadata", "--error-format=short", "lib.rs"],
                    cwd="witness", negative=True)
        c.require(re.search(r"slot\.rs:.*error\[E0310\].*`A` may not live long enough", log), log[-1500:])
        print("Rustc accepted A: 'b and rejected A: 'static in borrow_once")
    print("Both passes have identical MIR and all seven clients match production in", panic)


def verify(mode, panic):
    tree = mode + "_" + panic
    c.require(Path(HEADER).read_bytes() == (HERE / HEADER).read_bytes(), "Changed lending contract")
    log = c.run("Proof " + tree, command(tree, panic))
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2400:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + name, safe=True)
    for rule in ("pack_receiver", "defer_slot", "grant", "split_allocator_loan", "unwind_push", "unwind_pop"):
        c.check_body(log, "vec::" + rule, safe=False)

    def check(method, normal, unwind, prototype=False):
        fn = "slot::" + method
        c.check_body(log, fn, safe=prototype)
        text = log.partition("Verifying function '" + fn + "'")[2].split("Verifying function '", 1)[0]
        expected = normal if panic == "abort" else unwind
        c.require(text.count("Executing return statement") == expected, "Review returns in " + fn)

    check("finish", 1, 1)
    check("recover", 2, 2)
    check("Access_own_mono", 1, 1)
    check("forward", 2, 3, True)
    check("run", 2, 36, True)
    check("recast", 1, 1)
    check("discard", 1, 4, True)
    if mode == "forward":
        check("lend", 1, 4, True)
        for fn in ("borrow_once", "twice"):
            c.require("Verifying function 'slot::" + fn + "'" not in log, "Unexpected caller in first pass")
        print(tree, "verified the loan, cleanup and prototype")
    else:
        c.require("Verifying function 'slot::lend'" not in log, "Caller needs the checked loan prototype")
        check("borrow_once", 1, 4, True)
        check("twice", 1, 6, True)
        print(tree, "verified both caller bodies and safe prototypes")
    print(tree, log.strip().splitlines()[-1])


def controls():
    missing = "No matching heap chunks: "
    half = "    [1/2]lifetime_token('a);"
    owned = "plain::<T, A, V>(currentThread, p)"
    restored = "thread_token(currentThread) &*& " + owned
    intro = "    let x = view.ptr;"

    def provider(label, old, new, diagnostic, location, fn="lend", header=False):
        return label, "forward", header, old, new, diagnostic, location, fn, fn == "lend"

    yield provider("discard_unwind", "//@ on_unwind_ens thread_token(currentThread) &*& exists(dropping);",
                   "//@ on_unwind_ens false;", "Cannot prove false", "on_unwind_ens false;", "discard")
    yield provider("no_bound", " &*& lifetime_inclusion('a, lft_of_type::<A>()) == true", "",
                   "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))",
                   "req lifetime_inclusion(k, k1) == true", header=True)
    yield provider("more", half, "    lifetime_token('a);", missing + "lifetime_token(lft_of('a_typeid))",
                   "lifetime_token('a);", header=True)
    yield provider("no_return", "lifetime_token_trade_back(part, lft_of_type::<A>());", "",
                   missing + "[1/2]lifetime_token(lft_of('a_typeid))", "on_unwind_ens " + restored)
    yield provider("late", "if state != dropping {", "if state == dropping {",
                   missing + "vec::Vec<T, A>(currentThread,", "req Vec::<T, A>(t, ?before")
    recover = "recover(t, x, part, 'a, 1/4);"
    yield provider("no_recovery", recover, "", missing + "[part]lifetime_token(lft_of_type(A_typeid))",
                   "req close_lifetime_trade_token(q1, k1,")
    yield provider("wrong_amount", recover, recover.replace("1/4", "1/2"),
                   missing + "borrow_end_token(k, lifetime_token_(1/2, lft_of('a_typeid)))",
                   "borrow_end_token(k, lifetime_token_(q, parent))")
    yield provider("no_receiver", "close contents::<T, A>(t, x)();\n    // Keep one", "// Keep one",
                   missing + "slot::contents(T_typeid, A_typeid, currentThread, p)()",
                   "contents::<T, A>(t, p as *Vec<T, A>)()")
    yield provider("bad_pair", "(x as *mut Y, a, b)", "(x as *mut Y, b, a)",
                   "Cannot prove get_std_tuple_3__1(result) = a", "result.1 == a", "recast")
    yield provider("no_parent", "borrow_end(k, lifetime_token_(q, parent));", "",
                   missing + "[_]lifetime_token_(q, parent)()", "open lifetime_token_(q, parent)();", "finish")
    yield provider("no_repay", "borrow_end(k, sep(receiver, guard));", "", missing + "[_]sep(slot::contents(",
                   "open sep(receiver, guard)();", "finish")

    def caller(label, old, new, diagnostic, location, fn="borrow_once", header=False, prototype=False):
        return label, "caller", header, old, new, diagnostic, location, fn, prototype

    # These four weaken the very same prototype used in the caller pass.
    for name, prefix, tail in (("normal", "ens ", "\n"), ("unwind", "on_unwind_ens ", " [1/2]")):
        before = prefix + restored + " &*&" + tail
        yield caller("vector_" + name, before, before.replace(owned + " &*&", ""),
                     missing + "slot::plain<T, A, vec::Vec<T, A>>(currentThread, x)",
                     prefix + "thread_token(currentThread) &*& plain::<T, A, Vec<T, A>>(currentThread, x);",
                     header=True)
        amount = half if name == "normal" else " p) &*& [1/2]lifetime_token('a);"
        yield caller("fraction_" + name, amount, amount.replace("1/2", "1/4"),
                     missing + "lifetime_token(func_lft)", "fn borrow_once<'b,", header=True)
    scope = "        //@ let_lft 'a = func_lft;"
    claim = "assert lifetime_inclusion('b, lft_of_type::<A>()) == true;"
    yield caller("whole", scope, scope + "\n        //@ " + claim,
                 "Cannot prove lifetime_inclusion(lft_of('b_typeid), lft_of_type(A_typeid))", claim)
    claim = "assert lifetime_inclusion('b, func_lft) == true;"
    yield caller("extend", intro, intro + "\n    //@ " + claim,
                 "Cannot prove lifetime_inclusion(lft_of('b_typeid), func_lft)", claim, "twice")
    claim = "assert [?f]lifetime_token(lft_of_type::<A>());"
    yield caller("require_token", intro, intro + "\n    //@ " + claim,
                 missing + "[_]lifetime_token(lft_of_type(A_typeid))", claim, "twice")
    yield caller("no_close", "    close source::<T, A>(_t, view.ptr)();", "",
                 missing + "slot::source(T_typeid, A_typeid,", "req close_full_borrow_token(P, ?q, ?k)",
                 "twice", prototype=True)


def reject(case):
    label, mode, spec, old, new, diagnostic, location, method, prototype = case
    root = mode + "_unwind"
    header = HEADER
    if spec:
        header = label + ".rsspec"
        Path(header).write_text(change(Path(HEADER).read_text(), old, new))
    else:
        c.mutate_ghost(root, label, SLOT, (old, new))
        root = label
    c.audit_assumptions(root)
    log = c.run(label, command(root, "unwind", header, False), negative=True)
    lines = log.splitlines()
    pos = next((i for i, line in enumerate(lines) if ": error:" in line), -1)
    fn = "slot::" + method
    context = ("Function '" + fn + "': Function prototype implementation check" if prototype
               else "Verifying function '" + fn + "'")
    c.require(0 <= pos < len(lines) - 1 and diagnostic in lines[pos] and location in lines[pos + 1]
              and ": note: " + context in log, log[:3000])
    print("Rejected", label, "in", fn)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    print("Checking the temporary allocator loan. Neither pass permits ghost assumptions.")
    mutants = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, MODES))
        refinements = [pool.submit(closed.refine, ("forward", p)) for p in MODES] if workers > 2 else []
        # Establish the scalar contract before importing it and check
        # the loan's prototype before using it in each panic mode.
        verify("forward", "abort")
        list(pool.map(lambda case: verify(*case), [("forward", "unwind"), ("caller", "abort")]))
        verify("caller", "unwind")
        if not refinements:
            list(pool.map(closed.refine, [("forward", p) for p in MODES]))
        for job in refinements:
            job.result()
        list(pool.map(reject, mutants))
    print(f"Temporary loan passed. 4 proofs, 2 refinements and {len(mutants)} expected failures.")


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-lend-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
