"""Use the one-operation proof on an ordinary closed loan, including cleanup."""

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
from repros import closed, entry, field, frame, partition
from repros.returning import erase

HERE = Path(__file__).resolve().parent
HEADER = "scoped_entry.rsspec"
CLIENT = partition.CLIENT


def variants(code):
    base = (HERE / "scoped_entry.rs").read_text()
    # Share the end rule, address-preserving cast and verified unwrap.
    old = (c.HERE / "reborrow.rs").read_text()
    base = change(base, "// CHILD", section(old, "pred saved", "\n}"))
    old = (HERE / "returning.rs").read_text()
    helpers = section(old, "unsafe fn recast", "\n}") + "\n\n" + section(old, "unsafe fn unpack", "\n}")
    base = change(base, "// HELPERS", helpers)

    # The body forwards the exact slot contract and converts Some to a tuple.
    contract = section(entry.exchange(), "/*@\nreq thread_token", "\n/*@\nsafety_proof")
    contract = contract.removesuffix("\n/*@\nsafety_proof")
    contract = re.sub(r"\bp\b", "base", contract).replace("e.ptr", "(p as *Vec<T, A>)")
    contract = change(
        contract,
        "result.original == value &*& result.popped == Option::Some(replacement)",
        "result.0 == value &*& result.1 == replacement",
    )
    base = change(base, "// CONTRACT", contract)

    # Use keep_prefix's complete restoration proof on all three exits.
    safety = section(
        code.split("fn keep_prefix")[1], "assert *x |-> ?init;", "    assert foreach(original, own(t));\n    close contents"
    ).removesuffix("\n    close contents")
    safety = change(
        safety,
        section(safety, "            assert pair.original", "own(t, pair);"),
        "            assert pair.0 == value;\n            assert pair.1 == replacement;",
    )
    base = change(base, "// RESTORE", safety)
    prefix, after = base.split("// CALLERS")
    helpers, method = prefix.split("unsafe fn perform")
    provider = code + "\n" + prefix + erase(after)
    client = code + "\n" + helpers + "unsafe fn perform" + erase(method) + after
    c.require(erase(provider) == erase(client), "Different Rust sources")
    return provider, client


def stage():
    c.prepare()
    partition.build()
    root = Path("partition")
    proof = (root / CLIENT).read_text() + "\n" + entry.client((root / closed.VEC).read_text())
    provider, client = variants(proof)
    shutil.copytree(root, "caller")
    shutil.copyfile(HERE / HEADER, HEADER)
    for tree, source in (("partition", provider), ("caller", client)):
        Path(tree, CLIENT).write_text(source)
        c.audit_assumptions(tree)
    print("Ordinary loan, conditional public prototypes, checked perform interface. No -allow_assume.")


def interface(name=HEADER):
    return ["-extern_spec", "round_trip=" + name]


def selected(tree, log):
    entry.selected(tree, log)
    caller = tree.startswith("caller_")
    unwind = tree.endswith("_unwind")
    src = Path(tree, CLIENT).read_text()

    def check(fn, normal, cleanup, prototype=False):
        name = "round_trip::" + fn
        c.check_body(log, name, safe=prototype)
        block = log.partition(f"Verifying function '{name}'")[2].split("Verifying function '", 1)[0]
        expected = cleanup if unwind else normal
        c.require(block.count("Executing return statement") == expected, "Review returns in " + name)

    def visit(fn, statement, normal, cleanup):
        start = src.index("fn " + fn + "<")
        end = src.index("\n}", src.index("\n{\n", start))
        c.require(src[start:end].count(statement) == 1, "Review " + fn + " " + statement)
        line = src.count("\n", 0, src.index(statement, start)) + 1
        site = re.escape(f"{tree}/{CLIENT}({line},")
        hits = len(re.findall(site + r"[\d,-]+\): Executing statement", log))
        expected = cleanup if unwind else normal
        c.require(hits == expected, f"Review {fn} line {line}, got {hits} visits instead of {expected}")

    check("recast", 1, 1)
    check("unpack", 1, 3)
    check("end_child", 2, 2)
    check("exchange", 2, 6, True)
    if caller:
        c.require("Verifying function 'round_trip::perform'" not in log, "Expected the checked prototype")
        check("inside", 1, 12, True)
        check("scoped", 2, 24, True)
        visit("inside", "full_borrow_mono('b, func_lft", 1, 1)
        visit("scoped", "reborrow(k, 'a, receiver);", 2, 2)
        visit("scoped", "            end_child('a, local, receiver, q);", 0, 2)
        visit("scoped", "//@ end_child('a, local, receiver, q);", 2, 4)
        print("Checked the two safe callers and recovery of the original closed loan", tree)
    else:
        for name in ("inside", "scoped"):
            c.require(f"Verifying function 'round_trip::{name}'" not in log, "Unexpected caller " + name)
        check("perform", 1, 3, True)
        visit("perform", "local_entry::<'s,", 1, 1)
        visit("perform", "assert pair.1 == replacement;", 1, 1)
        visit("perform", "vec::restore_header(x, 1, v0);", 0, 1)
        visit("perform", "vec::restore_header(r, 1/2, shorter);", 0, 1)
        visit("perform", "assert retired.buf == init.buf;", 1, 3)
        visit("perform", "assert foreach(original, own(t));\n    finish_entry", 1, 3)
        visit("perform", "finish_entry('s, t, x, key);", 1, 3)
        print("Checked perform against its prototype, including both values and buffer identity", tree)


def verify(panic):
    def run(base, count):
        c.require(Path(HEADER).read_bytes() == (HERE / HEADER).read_bytes(), "Different perform contract")
        return partition.verify(panic, outcomes=count, check_extra=selected, base=base, extra=interface())

    lifetime = run("partition", 7)
    c.require(run("caller", 8) == lifetime, "Different elided push lifetime")
    left, right = (Path(t + "_" + panic, CLIENT).read_text() for t in ("partition", "caller"))
    c.require(erase(left) == erase(right), "Different executable Rust in " + panic)
    return lifetime


def compare(left, right, panic):
    entry.compare_clients(left, right, panic)
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    c.require(right == closed.rustc("caller_" + panic, args), "Different MIR between proof passes")
    calls = {
        "scoped": ("inside::<T, A>(",),
        "inside": ("perform::<'_, T, A, Vec<T, A>>(",),
        "perform": ("recast::<V, Vec<T, A>, T>(", "exchange::<T, A>(", "unpack::<T>("),
        "unpack": ("Option::<T>::unwrap(",),
        "recast": (),
    }
    for fn, targets in calls.items():
        body = field.mir_function(right, fn)
        c.require(body == field.mir_function(left, fn), "Changed production caller MIR in " + fn)
        for target in targets:
            c.require(body.count(target) == 1, "Review " + target + " in " + fn)
        names = {local: name for name, local in re.findall(r"debug (\w+) => (_\d+);", body)}
        drops = [names.get(local) for local in re.findall(r"\bdrop\((_\d+)\)", body)]
        expected = []
        if fn in ("scoped", "inside"):
            c.require(body.count("::take(") == body.count("::unwrap(") == 2, "Review moves in " + fn)
            expected = ["output", "output", "input"]
            if panic == "unwind":
                expected += ["output", "input"]
        elif fn == "unpack" and panic == "unwind":
            expected = ["original"]
        c.require(drops == expected, f"Review {fn} drops {drops}")
    print("Identical MIR across both passes, checked calls and drops for five new functions", panic)


def controls():
    earlier = "    //@ full_borrow_mono('b, func_lft, contents::<T, A>(currentThread, x));"
    end = "end_child('a, local, receiver, q);"
    closed = "    local_entry::<'s, T, A>('s, t, e);"
    tail = "    finish_entry('s, t, x, key);"
    restore = "                vec::restore_header(r, 1/2, shorter);"
    branch = "    lifetime_inclusion('s, lft_of_type::<A>()) == true &*&\n"
    half = "thread_token(currentThread) &*& [1/2]lifetime_token('s);"
    # Test the prototype against stronger promises and weaker requirements.
    for label, fn, prototype, old, new, reason in (
        (
            "no_bound", "header", True, branch, "",
            "Cannot prove lifetime_inclusion(lft_of('s_typeid), lft_of_type(A_typeid))",
        ),
        (
            "promise", "header", True, "result.1 == replacement", "result.1 == value",
            "Cannot prove get_std_tuple_2__1(result0) = value",
        ),
        (
            "no_panic", "header", True, "on_unwind_ens " + half, "on_unwind_ens false;",
            "Cannot prove false.",
        ),
        (
            "more", "header", True, half, half.replace("[1/2]", ""),
            "No matching heap chunks: lifetime_token(lft_of('s_typeid))",
        ),
        (
            "no_entry", "perform", True, closed, "",
            "No matching heap chunks: round_trip::Entry_own('s_typeid,",
        ),
        (
            "alias", "perform", True, closed, closed + "\n    assert *x |-> ?dup;",
            "No matching heap chunks: points_to<vec::Vec<T, A>>(p, _)",
        ),
        (
            "missing_end", "perform", True, tail, "",
            "No matching heap chunks: [1/2]lifetime_token(lft_of('s_typeid))",
        ),
        (
            "pop_unwind", "perform", True, restore, "",
            "No matching heap chunks: [h]points_to<raw_vec::RawVec<T, A>>(field_ptr(header,",
        ),
        (
            "push_unwind", "perform", True, "                vec::restore_header(x, 1, v0);", "",
            "No matching heap chunks: [h]points_to<raw_vec::RawVec<T, A>>(field_ptr(p,",
        ),
        (
            "swap_in", "perform", False, "(e, first, second)", "(e, second, first)",
            "No matching heap chunks: vec::final_input<T>",
        ),
        (
            "no_shorten", "inside", False, earlier, "",
            "No matching heap chunks: full_borrow(lft_of(typeid_of_lft(func_lft)),",
        ),
        (
            "parent_bound", "inside", False, earlier, "    //@ assert lifetime_inclusion('b, lft_of_type::<A>()) == true;\n" + earlier,
            "Cannot prove lifetime_inclusion(lft_of('b_typeid), lft_of_type(A_typeid))",
        ),
        (
            "reuse", "inside", False, earlier, earlier + "\n    //@ assert full_borrow('b, contents::<T, A>(currentThread, x));",
            "No matching heap chunks: full_borrow(lft_of('b_typeid),",
        ),
        (
            "swapped", "inside", False, "Returned { original: a, popped: b }", "Returned { original: b, popped: a }",
            "Cannot prove get_returned::Returned_original(result4) = value",
        ),
        (
            "no_child", "scoped", True, "    reborrow(k, 'a, receiver);", "",
            "No matching heap chunks: end_reborrow_token(_, lft_of('a_typeid), _)",
        ),
        (
            "no_restore", "scoped", False, "    //@ " + end, "",
            "No matching heap chunks: [q]lifetime_token(lft_of('a_typeid))",
        ),
        (
            "no_unwind", "scoped", True, "            " + end, "",
            "No matching heap chunks: full_borrow(lft_of('a_typeid),",
        ),
        (
            "overlap", "scoped", True, "    reborrow(k, 'a, receiver);", "    reborrow(k, 'a, receiver);\n    assert full_borrow('a, receiver);",
            "No matching heap chunks: full_borrow(lft_of('a_typeid),",
        ),
        (
            "reversed", "scoped", False, "(child, pair.original, pair.popped)", "(child, pair.popped, pair.original)",
            "Cannot prove get_returned::Returned_original(get_returned::Returned_popped(result4)) = value",
        ),
    ):
        yield label, fn, prototype, old, new, reason


def reject(label, root, name, prototype, reason, header=HEADER):
    c.audit_assumptions(str(root))
    cmd = [*frame.VF, *c.UNWIND, *interface(header), str(root / "lib.rs")]
    log = c.run(label, cmd, negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    where = (
        f"Function '{name}': Function prototype implementation check"
        if prototype
        else f"Verifying function '{name}'"
    )
    c.require(
        reason in first and ": note: " + where in log,
        f"Review {label} in {name}, expected {reason}\n{first[:550]}\n{log[-900:]}",
    )
    print("Rejected", label, "in", name, first[:180])


def negative(case):
    label, fn, prototype, old, new, reason = case
    root = Path("scoped_bad_" + label)
    provider = fn in ("perform", "header")
    shutil.copytree("partition_unwind" if provider else "caller_unwind", root)
    header = HEADER
    if fn == "header":
        fn = "perform"
        header = "bad_" + label + ".rsspec"
        Path(header).write_text(change(Path(HEADER).read_text(), old, new))
    else:
        path = root / CLIENT
        code = path.read_text()
        start = code.index("fn " + fn + "<")
        end = code.index("\n}", code.index("\n{\n", start)) + 2
        path.write_text(code[:start] + change(code[start:end], old, new) + code[end:])
    reject(label, root, "round_trip::" + fn, prototype, reason, header)


def body_control(case):
    label, _, _, prototype, reason = case
    root, name = partition.mutant(case)
    reject(label, root, name, prototype, reason)


def main():
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix="vf-scoped-entry-") as work:
        os.chdir(work)
        stage()
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(verify, "abort")
            unwind = pool.submit(verify, "unwind")
            abort.result()
            lifetime = unwind.result()
            targets = [
                case for case in partition.controls(lifetime) if case[1] in (c.POP, c.PUSH) and not case[3]
            ]
            extra = list(controls())
            first = pool.submit(partition.compare, "abort", check_extra=compare)
            jobs = [pool.submit(partition.compare, "unwind", check_extra=compare)]
            jobs.extend(pool.submit(negative, case) for case in extra)
            jobs.extend(pool.submit(body_control, case) for case in targets)
            first.result()
            jobs.append(pool.submit(partition.bad_refinement))
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"Checked the closed loan and exact values, {len(targets)} target controls, "
        f"{len(extra)} interface and caller controls, one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
