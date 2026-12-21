"""Connect the one-slot contracts to both public prototypes and a safe caller."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import resource
import shutil
import tempfile
import time

import check as c
import regions
from functional import GHOST
from indexed import change, section
from repros import backing, closed, elided, field, frame

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT = frame.CLIENT


def post(code, unwind=False):
    # Reuse the complete old postcondition as a checked assertion. The
    # prototype binds v0, id, p, cap, n, xs and spare before the call.
    first = "on_unwind_ens" if unwind else "ens "
    clause = section(code, "    " + first, ";").removeprefix("    " + first).strip()
    names = {"currentThread": "_t", "result": "ret", "v": "v0"}
    clause = re.sub(r"\b(currentThread|result|v)\b", lambda m: names[m[0]], clause)
    return "assert " + clause.replace("\n", "\n        ")


def push(before):
    code = frame.push(before)
    code = change(
        code,
        "        assert array_at_lft(_, base, len, ?elems);",
        """        let id = aid;
        let p = base;
        let n = len;
        let cap = capacity;
        assert array_at_lft(id.lft, p, n, ?xs);
        assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
        split_spare(id.lft, p, n, cap);""",
    )
    code = change(
        code,
        "            unwinding => {",
        """            unwinding => {
                join_spare(id.lft, p, n, cap);
                """
        + post(before, True),
    )
    return change(
        code,
        "            returning(ret) => {",
        """            returning(ret) => {
                if n == cap {
                    join_spare(id.lft, p, n, cap);
                } else {
                    open array_at_lft_(id.lft, p + (n + 1), 0, _);
                    open saved_tail(id.lft, p, n, cap, _);
                }
                """
        + post(before),
    )


def pop(before):
    code = frame.pop(before)
    code = change(
        code,
        "        let outcome = call();",
        """        assert Vec(_t, v0, ?id, ?p, ?cap, ?n);
        Vec_inv();
        assert array_at_lft(id.lft, p, n, ?xs);
        assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
        split_last(_t, id.lft, p, n);
        let outcome = call();""",
    )
    code = change(
        code,
        "            returning(ret) => {",
        """            returning(ret) => {
                if n != 0 {
                    put_spare(id.lft, p, n, cap);
                }
                """
        + post(before),
    )
    code = change(code, "                assert Vec(_t, v0, ?id, ?p, ?cap, ?n);\n", "")
    code = change(code, "                assert ref_readonly_end_token(?header, self, 1/2);\n", "")
    code = change(code, "                assert [1/2](*self |-> ?shorter);\n", "")
    return change(
        code,
        "            unwinding => {",
        """            unwinding => {
                rejoin_last(_t, id.lft, p, n, xs);
                """
        + post(before, True),
    )


def targets(before):
    code = backing.target(before)
    for name, edit in ((c.POP, pop), (c.PUSH, push)):
        old = closed.method(code, name)
        new = edit(old)
        c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed " + name)
        code = change(code, old, new)
    return frame.final_input(code) + "\n" + (HERE / "partition.rs").read_text()


def trip(before):
    code = frame.trip(before)
    code = change(
        code,
        "    let outcome = call();",
        """    vec::split_spare(aid0.lft, p0, n0, cap0);
    let outcome = call();""",
    )
    code = change(
        code,
        "                vec::retire_last(t, aid.lft, base, size, capacity);",
        """                assert vec::final_input(t, aid.lft, base, size, ?pending);
                vec::retire_input(t, aid.lft, base, size, size);
                leak <T>.own(t, head(pending));""",
    )
    code = change(
        code,
        "    assert *x |-> ?last;",
        """    vec::join_spare(aid0.lft, p0, n0, cap0);
    assert *x |-> ?last;""",
    )
    c.require(GHOST.sub("", before).split() == GHOST.sub("", code).split(), "Changed round trip")
    return code


def build():
    c.fixed_parameters("verified", "partition", clients=False)
    root = Path("partition")
    (root / "reborrow.rs").unlink()
    lib = root / "lib.rs"
    lib.write_text(change(lib.read_text(), "mod reborrow;", ""))
    for name, edit in ((VEC, targets), (CLIENT, trip)):
        path = root / name
        path.write_text(edit(path.read_text()))
    client = root / CLIENT
    proof = client.read_text()
    client.write_text(proof + view(proof))
    c.audit_assumptions("partition")


def view(proof):
    ordinary = closed.direct.ordinary_view()
    ordinary = change(ordinary, section(ordinary, "lem finish<T, A>", "\n}"), "")
    caller = (HERE / "partition_client.rs").read_text()
    template = backing.exact_view(proof)
    unwind = section(template, "on_unwind_ens ", ";").removeprefix("on_unwind_ens ")
    caller = change(caller, "ROUND_TRIP_UNWIND", unwind)
    safety = section(template, "safety_proof {", "\n}")
    safety = change(
        safety,
        "    vec::split_spare(aid0.lft, p0, n0, cap0);",
        """    assert array_at_lft(aid0.lft, p0, n0, ?original);
    assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0, ?free);
    vec::split_spare(aid0.lft, p0, n0, cap0);""",
    )
    safety = change(
        safety,
        "        returning(pair) => {",
        """        returning(pair) => {
            vec::join_spare(aid0.lft, p0, n0, cap0);
            assert array_at_lft(aid0.lft, p0, n0, original);
            assert foreach(original, own(t));
            assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0,
                if n0 == cap0 { free } else { cons(some(replacement), tail(free)) });
            assert pair.original == value;
            assert pair.popped == Option::Some(replacement);""",
    )
    join = "vec::join_spare(aid0.lft, p0, n0, cap0);"
    safety = change(
        safety,
        "        }\n    }\n    " + join,
        """            vec::join_spare(aid0.lft, p0, n0, cap0);
            assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0,
                if h == 1 { free } else { cons(some(replacement), tail(free)) });
        }
    }
    assert *x |-> ?retired;
    assert retired.buf == init.buf;
    assert retired.len == init.len;
    assert Vec(t, retired, aid0, p0, cap0, n0);
    assert array_at_lft(aid0.lft, p0, n0, original);
    assert foreach(original, own(t));""",
    )
    caller = change(caller, "VIEW_PROTOTYPE", safety)
    return "\nuse core::marker::PhantomData;\n" + ordinary + "\n\n" + caller


def controls(lifetime):
    for label, fn, changes, reason in frame.controls():
        if fn in (c.POP, c.PUSH):
            edits = [(old.replace(".vf_", "."), new.replace(".vf_", ".")) for old, new in changes]
            yield label, fn, edits, False, reason

    slot = elided.SLOT.replace("'a", lifetime)
    missing = "No matching heap chunks: "
    array = missing + "array_at_lft_<T>("
    for label, fn, old, new, reason in (
        (
            "static",
            c.PUSH,
            slot,
            elided.SLOT.replace("'a", "'static"),
            missing + "full_borrow(lft_of('static_typeid)",
        ),
        (
            "second_access",
            c.PUSH,
            slot,
            slot + "\n                    assert points_to_at_lft(id.lft, p + n, value);",
            "points_to_at_lft<T>(",
        ),
        ("whole_push", c.PUSH, "split_spare(id.lft, p, n, cap);", "", array),
        ("stale_tail", c.PUSH, "cap - (n + 1), tail(spare)", "cap - (n + 1), spare", "tail(dummy)) == dummy"),
        (
            "panic_tail",
            c.PUSH,
            "join_spare(id.lft, p, n, cap);\n                assert thread_token",
            "assert thread_token",
            array,
        ),
        ("whole_pop", c.POP, "split_last(_t, id.lft, p, n);", "", missing + "vec::final_input<T>"),
        (
            "wrong_last",
            c.POP,
            "ret == Option::Some(nth(n - 1, xs))",
            "ret == Option::Some(head(xs))",
            "Option::Some(head(elems))",
        ),
        ("panic_last", c.POP, "rejoin_last(_t, id.lft, p, n, xs);", "", missing + "array_at_lft<T>"),
        (
            "short_pop",
            c.POP,
            "put_spare(id.lft, p, n, cap);",
            "assert n < usize::MAX;\n                    put_spare(id.lft, p, n, cap);",
            "Cannot prove len < 18446744073709551615.",
        ),
        (
            "short_push",
            c.PUSH,
            "open saved_tail(id.lft, p, n, cap, _);",
            "assert n + 1 < usize::MAX;\n                    open saved_tail(id.lft, p, n, cap, _);",
            "Cannot prove (len0 + 1) < 18446744073709551615.",
        ),
    ):
        yield label, fn, [(old, new)], True, reason
    join = "vec::join_spare(aid0.lft, p0, n0, cap0);"
    for label, old, new, reason in (
        (
            "wrong_slot",
            "if n0 == cap0 { free } else { cons(some(replacement), tail(free)) }",
            "if n0 == cap0 { free } else { cons(some(value), tail(free)) }",
            "cons(some(value), tail(dummy))",
        ),
        (
            "wrong_panic",
            "if h == 1 { free } else { cons(some(replacement), tail(free)) }",
            "free",
            "== dummy",
        ),
        (
            "panic_join",
            join + "\n            assert array_at_lft_(aid0.lft",
            "assert array_at_lft_(aid0.lft",
            array,
        ),
    ):
        yield label, "keep_prefix", [(old, new)], True, reason
    yield "swapped", "keep_prefix", [
        ("(view.ptr, value, replacement)", "(view.ptr, replacement, value)")
    ], False, missing + "vec::final_input<T>"
    yield "early", "round_trip", [
        (
            "//@ borrow_end(k, sep(frame, cell));",
            "//@ assert *x |-> _;\n            //@ borrow_end(k, sep(frame, cell));",
        )
    ], False, "points_to_<vec::Vec<T, A>>"
    yield "stale", "round_trip", [
        ("ghost_cell_mutate(key, next);", "assert true;")
    ], False, "Cannot prove item == replacement"


def mutant(case):
    label, fn, changes, prototype, reason = case
    root = Path("bad_" + label)
    shutil.copytree("partition_unwind", root)
    method = fn in (c.POP, c.PUSH)
    path = root / (VEC if method else CLIENT)
    code = path.read_text()
    if method:
        part = closed.method(code, fn)
    else:
        part = section(code, "fn " + fn + "<", "\n@*/\n{\n")
        start = code.index(part)
        part = code[start : code.index("\n}", start + len(part)) + 2]
    new = part
    for old, replacement in changes:
        new = change(new, old, replacement)
    path.write_text(change(code, part, new))
    c.audit_assumptions(str(root))
    name = (c.VEC if method else "round_trip::") + fn
    return root, name


def check_selection(log, panic):
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + name, safe=True)
    for name in ("round_trip", "keep_prefix", "Loan_send", "Loan_own_mono"):
        c.check_body(log, "round_trip::" + name, safe=True)
    c.check_body(log, "round_trip::from_borrow", safe=False)
    for name in (
        "split_spare",
        "join_spare",
        "split_last",
        "rejoin_last",
        "put_spare",
        "retire_input",
        "restore_header",
        "retire_last",
        "append_slot",
        "activate_slot",
        "lend_slot",
        "lend_zst",
    ):
        c.check_body(log, "vec::" + name, safe=False)


def verify(panic, *, outcomes=2, check_extra=None, base="partition", extra=()):
    tree = base + "_" + panic
    shutil.copytree(base, tree)
    if panic == "abort":
        c.abort_outcomes(tree, (VEC, 4), (RAW, 3), (CLIENT, outcomes))
    else:
        c.import_constant(tree)
    path = Path(tree, VEC)
    source = path.read_text()
    lifetime = elided.discover(tree, source, panic, extra=extra)
    elided.install(tree, source, lifetime)
    flags = c.ABORT if panic == "abort" else c.UNWIND
    log = c.run("VeriFast " + tree, [*frame.VF, *flags, *extra, "-verbose", "1", tree + "/lib.rs"])
    check_selection(log, panic)

    # Demand execution of the full assertions in the public prototypes.
    # Abort mode must visit neither unwind assertion.
    staged = path.read_text()
    for name in (c.POP, c.PUSH):
        old = closed.method(Path("verified", VEC).read_text(), name)
        for unwind in (False, True):
            statement = post(old, unwind)
            c.require(staged.count(statement) == 1, "Review the full assertion for " + name)
            line = staged[: staged.index(statement)].count("\n") + 1
            event = f"{tree}/{VEC}({line},17-23): Executing statement"
            hits = log.count(event)
            expected = (1 if panic == "unwind" else 0) if unwind else 2
            c.require(
                hits == expected, f"{name} {panic} unwind={unwind}, expected {expected} visits, got {hits}"
            )
    print(
        "Selected both public prototypes and bodies, nine accessors, two clients and full postconditions",
        panic,
    )
    if check_extra:
        check_extra(tree, log)
    print(log.strip().splitlines()[-1])
    return lifetime


def compare(panic, *, check_extra=None, check_trip=None):
    tree = "partition_" + panic
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    baseline = "source_" + panic
    candidate = "covariant_" + panic
    # Compare against both production modules with their original type
    # declarations. Only the safe prototype harness fixes RawVec parameters.
    for copy in (baseline, candidate):
        shutil.copytree(tree, copy)
    for file in c.MODULES:
        shutil.copyfile(Path("original", file), Path(baseline, file))
    shutil.copyfile(Path("verified", RAW), Path(candidate, RAW))
    c.audit_assumptions(candidate)

    methods, dump = c.mir(tree, args, borrow=True)
    public, normal = c.mir(candidate, args, borrow=True)
    production, before = c.mir("original", args, borrow=True)
    c.require(dump == normal == before, "Push borrow checking changed " + panic)
    regions.check(dump)
    c.require(public == methods, "Parameter marker changed selected MIR " + panic)

    def push_body(result):
        (method,) = result["Vec", c.PUSH]
        return re.sub(regions.SPAN, "vec/mod.rs", method)

    c.require(push_body(methods) == push_body(production), "Changed push MIR " + panic)
    left = closed.rustc(baseline, args)
    right = closed.rustc(tree, args)
    for fn in ("from_borrow", "round_trip", "keep_prefix"):
        body = field.mir_function(right, fn)
        c.require(body == field.mir_function(left, fn), "Changed caller MIR " + fn)
        if fn == "round_trip":
            for call in ("::push_within_capacity(", "core::mem::replace::<T>(", "::pop("):
                c.require(body.count(call) == 1, "Review " + call)
            if check_trip:
                check_trip(body, panic)
            elif panic == "unwind":
                drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", body)
                c.require(
                    len(drops) == 2
                    and "debug original => " + drops[0] + ";" in body
                    and "debug replacement => " + drops[1] + ";" in body,
                    "Review round trip cleanup",
                )
        if fn == "keep_prefix":
            c.require(
                body.count("round_trip::<T, A>(") == 1
                and body.count(" -> [") == 1
                and "cleanup" not in body
                and "drop(" not in body,
                "Review wrapper cleanup",
            )
    if check_extra:
        check_extra(left, right, panic)
    print("Compared all selected methods without the marker, push regions and safe caller MIR", panic)
    c.refine(baseline, candidate, args)


def reject(case, *, prepare=mutant):
    label, _, _, prototype, reason = case
    root, name = prepare(case)
    log = c.run(label, [*frame.VF, *c.UNWIND, str(root / "lib.rs")], negative=True)
    first = next((s for s in log.splitlines() if ": error:" in s), "")
    where = (
        f"Function '{name}': Function prototype implementation check"
        if prototype
        else f"Verifying function '{name}'"
    )
    c.require(
        reason in first and ": note: " + where in log,
        f"Review {label} in {name}, expected {reason}\n{first[:500]}\n{log[-900:]}",
    )
    print("Rejected", label, "in", name, first[:180])


def bad_refinement():
    root = Path("wrong_increment")
    shutil.copytree("covariant_abort", root)
    path = root / VEC
    source = path.read_text()
    old = closed.method(source, c.PUSH)
    path.write_text(change(source, old, change(old, "self.len += 1;", "self.len += 2;")))
    log = c.run(
        "Negative refinement", [*c.REFINE, c.ARGS, "source_abort/lib.rs", str(root / "lib.rs")], negative=True
    )
    c.require(
        f"In function {c.VEC}{c.PUSH}," in log
        and "USizeValue 8 1]" in log
        and "USizeValue 8 2] are not equal" in log,
        log[-2000:],
    )
    print("Rejected incompatible increment in public push")


def main():
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix="vf-partition-") as work:
        os.chdir(work)
        c.prepare()
        build()
        print("Checking public one-slot contracts with conditional backing, without -allow_assume")
        verify("abort")
        lifetime = verify("unwind")
        cases = list(controls(lifetime))
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(compare, "abort")
            unwind = pool.submit(compare, "unwind")
            jobs = [pool.submit(reject, case) for case in cases]
            abort.result()
            jobs.append(pool.submit(bad_refinement))
            unwind.result()
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"Public one-slot proofs passed, {len(cases)} VeriFast controls and one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
