"""Check the closed unwind interface and its returning caller in one crate."""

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
from repros import backing, closed, pending

HERE = Path(__file__).resolve().parent
REPROS = c.HERE / "repros"
HEADER = "route.rsspec"
INDEX = "indexed.rs"
MODES = ("abort", "unwind")


def erase(code):
    # Preserve line numbers for comparison of the complete printed MIR.
    return c.indexed.GHOST.sub(lambda m: "\n" * m[0].count("\n"), code)


def adapters(source):
    # Give the implementation the exact functional contract of round_trip.
    # Its pointer argument is called p and its result is a pair of T.
    clause = section(source, "/*@\nreq thread_token", "\n@*/\n/*@\nsafety_proof").removesuffix("\n/*@\nsafety_proof")
    clause = change(clause, "result.original", "result.0")
    clause = change(clause, "result.popped == Option::Some(replacement)", "result.1 == replacement")
    clause = re.sub(r"\bp\b", "q", clause)
    clause = re.sub(r"\bx\b", "(p as *Vec<'r, T, A>)", clause)
    code = (HERE / "returning.rs").read_text()
    code = change(code, "// ROUND_TRIP_CONTRACT", clause)
    prefix, calls = code.split("// CALLERS")
    helpers, method = prefix.split("unsafe fn route")
    implementation = prefix + erase(calls)
    caller = helpers + "unsafe fn route" + erase(method) + calls
    c.require(erase(implementation) == erase(caller), "Different Rust sources")
    return implementation, caller


def shared(source):
    unwind = section(source, "on_unwind_ens ", ";").removeprefix("on_unwind_ens ")
    cleanup = (REPROS / "cleanup.rs").read_text()
    lemmas = "/*@\n" + section(cleanup, "pred failed", "\n@*/")
    lemmas = change(lemmas, "// ROUND_TRIP_UNWIND", unwind.replace("currentThread", "t"))
    # The checked assembly proof also supplies the two identity conversions.
    assembly = (REPROS / "assemble.rs").read_text()
    post = "<indexed::Vec<'r, T, A>>.own(currentThread, result)"
    assembly = change(assembly, post, post + " &*&\n    ready::<'r, T, A, Vec<'r, T, A>>(currentThread)")
    assembly = change(assembly, "    x\n}", """    //@ let body = ready_owner::<Vec<'r, T, A>>(currentThread);
    //@ produce_lem_ptr_chunk transfer(body, body)(q) {};
    //@ produce_lem_ptr_chunk transfer(body, body)(q) {};
    //@ close ready::<'r, T, A, Vec<'r, T, A>>(currentThread);
    x
}""")
    return "\n" + lemmas + "\n" + assembly + "\n"


def stage():
    c.prepare()
    c.fixed_parameters("verified", "jobs", clients=False)
    root = Path("jobs")
    vec = root / closed.VEC
    vec.write_text(backing.target(vec.read_text()))
    lib = root / "lib.rs"
    lib.write_text(change(lib.read_text(), "mod reborrow;", ""))
    (root / "reborrow.rs").unlink()
    c.indexed.add_index("jobs", c.HERE, c.SELECTED["Vec"][1], c.BOUND)
    index = root / INDEX
    code = change(index.read_text(), "use crate::vec::" + c.MAXIMUM + ";", "")
    code = change(code, c.MAXIMUM + "::<T>()", "crate::vec::" + c.MAXIMUM + "::<T>()")
    trip = (root / pending.TRIP).read_text()
    code += shared(trip)
    implementation, caller = adapters(trip)
    index.write_text(code + implementation)
    shutil.copyfile(HERE / HEADER, HEADER)
    pending.baseline("jobs", "production", "original")
    for tree, tail in (("jobs", implementation), ("calls", caller)):
        for panic in MODES:
            name = tree + "_" + panic
            shutil.copytree(root, name)
            Path(name, INDEX).write_text(code + tail)
            if panic == "abort":
                c.abort_outcomes(name, (closed.VEC, 4), ("raw_vec/mod.rs", 3), ("round_trip.rs", 1),
                                 (INDEX, 5), (pending.TRIP, 1))
            else:
                c.import_constant(name)
            c.audit_assumptions(name)
    for panic in MODES:
        left, right = (Path(t + "_" + panic, INDEX).read_text() for t in ("jobs", "calls"))
        c.require(erase(left) == erase(right), "Different staged Rust bodies")


def command(tree, panic, header=HEADER, verbose=True):
    flags = c.ABORT if panic == "abort" else c.UNWIND
    return [str(closed.BIN / "verifast"), "-skip_specless_fns", *(["-verbose", "1"] if verbose else []),
            "-extern_spec", "indexed=" + header, *flags, tree + "/lib.rs"]


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    code = closed.rustc("jobs_" + panic, args)
    calls = closed.rustc("calls_" + panic, args)
    c.require(code == calls, "Different MIR in the two proof passes")
    production = closed.rustc("production", args)
    c.check_constant(code)
    for mir in (code, production):
        c.indexed.compare_mir(mir, c.SELECTED["Vec"][1])

    def body(mir, name):
        return section(mir, "fn " + name + "(", "\n}")

    for fn in ("assemble", "recast", "unpack", "route", "execute", "owned", "construct", "scoped_use",
               "indexed_client::round_trip", "round_trip::round_trip"):
        c.require(body(code, fn) == body(production, fn), "MIR mismatch for " + fn)
    for fn, targets in (
        ("scoped_use", ("construct::",)),
        ("construct", ("assemble::", "owned::")),
        ("owned", ("execute::<'_, T, A, indexed::Vec<'_, T, A>>",)),
        ("execute", ("route::<'_, T, A, V>", "core::mem::drop::<V>")),
        ("route", ("recast::<V, indexed::Vec<'_, T, A>, T>", "indexed_client::round_trip::<T, A>", "unpack::<T>")),
    ):
        for target in targets:
            c.require(body(code, fn).count("= " + target) == 1, "Review " + target + " in " + fn)
    if panic == "unwind":
        for fn, names in (("execute", ["popped", "original", "x"]), ("construct", ["replacement", "value"])):
            text = body(code, fn)
            names_by_id = {local: name for name, local in re.findall(r"debug (\w+) => (_\d+);", text)}
            drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", text)
            c.require([names_by_id.get(local) for local in drops] == names, "Review cleanup in " + fn)
    print("Both passes have identical MIR and match the production callers in", panic)


def verify(tree, panic):
    name = tree + "_" + panic
    c.require(Path(HEADER).read_bytes() == (HERE / HEADER).read_bytes(), "Changed route contract")
    log = c.run("Proof " + name, command(name, panic))
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2400:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in (*c.SELECTED.values(), (c.indexed.METHOD, c.SELECTED["Vec"][1])):
        for method in names:
            c.check_body(log, prefix + method, safe=True)
    for fn in ("round_trip::round_trip", "indexed_client::round_trip"):
        c.check_body(log, fn, safe=True)

    def check(method, normal, unwind, prototype=False):
        fn = "indexed::" + method
        c.check_body(log, fn, safe=prototype)
        text = log.partition("Verifying function '" + fn + "'")[2].split("Verifying function '", 1)[0]
        expected = normal if panic == "abort" else unwind
        c.require(text.count("Executing return statement") == expected, "Review returns in " + fn)

    check("recover", 2, 2)
    check("assemble", 1, 1)
    check("recast", 1, 1)
    check("unpack", 1, 3)
    if tree == "jobs":
        check("route", 1, 3, True)
        c.require("Verifying function 'indexed::execute'" not in log, "Unexpected caller in first pass")
        print(name, "verified the route body and implementation of the closed prototype")
    else:
        c.require("Verifying function 'indexed::route'" not in log, "Caller needs the checked route prototype")
        check("execute", 1, 7)
        check("owned", 1, 2, True)
        check("construct", 1, 6)
        check("scoped_use", 1, 6)
        print(name, "verified the returning callers, owned prototype and cleanup paths")
    print(name, log.strip().splitlines()[-1])


def controls():
    # A stronger promise in the header must break the implementation proof.
    missing = "No matching heap chunks: "
    vector = "thread_token(currentThread) &*& *p |-> ?v &*& <V>.own(currentThread, v)"
    point = "thread_token(currentThread) &*& *p |-> ?v"
    implicit = "*to_drop |-> ?v &*& <T>.own(t, v)"

    def provider(label, old, new, diagnostic, location, fn="route", prototype=True, spec=False):
        return label, "jobs", spec, old, new, diagnostic, location, fn, prototype

    yield provider("promise", "result.0 == value", "result.0 == replacement",
                   "Cannot prove get_std_tuple_2__0(result0) = replacement", "result.0 == replacement", spec=True)
    yield provider("never", "on_unwind_ens " + vector, "on_unwind_ens false",
                   "Cannot prove false.", "on_unwind_ens false", spec=True)
    yield provider("no_restore", "recover::<'r, T, A>(t, x);", "",
                   missing + "points_to<indexed::Vec<'r, T, A>>", "assert *x |-> ?last;")
    yield provider("short", "last.len == size;", "last.len == size + 1;",
                   "Assertion might not hold. (Cannot prove get_indexed::Vec_buf", "last.len == size + 1;")
    yield provider("no_enter", "enter(p as *u8);", "", missing + "[_]indexed::ready_owner(indexed::Vec_type_info",
                   "open ready_owner::<Vec<'r, T, A>>(t)")
    yield provider("no_exit", "restore(p as *u8);", "", missing + "[_]indexed::ready_owner(V_typeid",
                   "open ready_owner::<V>(t)")
    yield provider("orig_swap", "(x as *mut Y, a, b)", "(x as *mut Y, b, a)",
                   "Cannot prove get_std_tuple_3__1(result) = a", "result.1 == a", "recast", False)
    yield provider("swap_trip", "(x, first, second);", "(x, second, first);",
                   "Cannot prove prefix = append(xs, cons(replacement, nil))", "prefix == append(xs, [replacement])",
                   prototype=False)
    yield provider("bad_pair", "(original, second)", "(second, original)",
                   "Cannot prove get_std_tuple_2__0(result0) = original", "result.0 == original", "unpack", False)

    # A weaker contract must fail where the caller needs the missing resource.
    def caller(label, old, new, diagnostic, location, fn="execute", prototype=False, spec=False):
        return label, "calls", spec, old, new, diagnostic, location, fn, prototype

    owner = missing + "own(V_typeid)(currentThread, v)"
    yield caller("unwind", "on_unwind_ens " + vector, "on_unwind_ens " + point, owner, implicit, spec=True)
    yield caller("lose_success", "ens " + vector + " &*&", "ens " + point + " &*&",
                 owner, "<T>.own(t, value);", spec=True)
    first, second = ("<T>.own(currentThread, " + value + ")" for value in ("value", "replacement"))
    for i, field in enumerate(("first", "replacement")):
        tail = " &*&\n    result.0"
        yield caller("lose_" + field, first + " &*& " + second + tail, (first if i else second) + tail,
                     missing + "own(T_typeid)(currentThread, get_std_tuple_2__" + str(i) + "(", implicit, spec=True)
    location = "is_transfer(_, ready_owner::<Vec<'r, T, A>>(t), ready_owner::<V>(t))"
    proof = "produce_lem_ptr_chunk transfer(body, body)(q) {};\n    "
    yield caller("witness", proof + "close ready", "close ready", missing + "indexed::is_transfer",
                 location, "owned", True)
    yield caller("no_assembly", "//@ " + proof + "//@ close ready", "//@ close ready",
                 missing + "indexed::is_transfer", location, "assemble")
    yield caller("unchanged", "Returned { original, popped: Some(popped) }",
                 "Returned { original: popped, popped: Some(original) }",
                 "Cannot prove get_returned::Returned_original(result1) = value", "result.original == value")
    yield caller("forever", "construct/*@::<'r, T, A>@*/", "construct/*@::<'static, T, A>@*/",
                 "Cannot prove lifetime_inclusion(lft_of('static_typeid), lft_of_type(A_typeid))",
                 "lifetime_inclusion('r, lft_of_type::<A>())", "scoped_use")
    exit_clause = "on_unwind_ens thread_token(currentThread) &*& *input |-> Option::"
    yield caller("early", exit_clause + "None;", exit_clause + "Some(v);",
                 "Cannot prove that 'std::option::Option::None'", "*input |-> Option::Some(v);", "scoped_use")


def reject(case):
    label, tree, spec, old, new, diagnostic, location, method, prototype = case
    root = tree + "_unwind"
    header = HEADER
    if spec:
        header = label + ".rsspec"
        Path(header).write_text(change(Path(HEADER).read_text(), old, new))
    else:
        c.mutate_ghost(root, label, INDEX, (old, new))
        root = label
    c.audit_assumptions(root)
    log = c.run(label, command(root, "unwind", header, False), negative=True)
    lines = log.splitlines()
    pos = next((i for i, line in enumerate(lines) if ": error:" in line), -1)
    fn = "indexed::" + method
    context = ("Function '" + fn + "': Function prototype implementation check" if prototype
               else "Verifying function '" + fn + "'")
    c.require(0 <= pos < len(lines) - 1 and diagnostic in lines[pos] and location in lines[pos + 1]
              and ": note: " + context in log, log[:3000])
    print("Rejected", label, "in", fn)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    print("Verifying the closed prototype before using it. Neither pass permits ghost assumptions.")
    mutants = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, MODES))
        refinements = [pool.submit(pending.refine, panic) for panic in MODES] if workers > 2 else []
        # The abort proof of the constant must precede its use on unwind.
        verify("jobs", "abort")
        list(pool.map(lambda case: verify(*case), [("jobs", "unwind"), ("calls", "abort")]))
        verify("calls", "unwind")
        if not refinements:
            list(pool.map(pending.refine, MODES))
        for job in refinements:
            job.result()
        list(pool.map(reject, mutants))
    print(f"Returning clients passed. 4 proofs, 2 refinements and {len(mutants)} expected failures.")


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-returning-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
