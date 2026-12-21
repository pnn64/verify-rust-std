"""Check storage lifetime evidence for one operation on an ordinary loan."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import resource
import shutil
import tempfile
import time
from indexed import change, section
from repros import closed, field, partition
import check as c

HERE = Path(__file__).resolve().parent


def qualify(text):
    return text.replace("struct_Vec_padding", "vec::struct_Vec_padding").replace(
        "final_input(", "vec::final_input("
    )


def client(source):
    code = (HERE / "entry.rs").read_text()
    for name, tag in ((c.POP, "POP"), (c.PUSH, "PUSH")):
        method = closed.method(source, name)
        spec = method[method.index("    /*@") : method.index("    /*@\n    safety_proof")]
        code = change(code, "// " + tag + "_CONTRACT", qualify(spec.rstrip().replace("self", "e.ptr")))
        old = closed.method(Path("verified", closed.VEC).read_text(), name)
        for unwind in (False, True):
            clause = qualify(partition.post(old, unwind).replace("self", "x"))
            code = change(code, tag + ("_UNWIND" if unwind else "_RETURN"), clause)
    return code + "\n" + exchange()


def exchange():
    # Keep the actual replace and slot loan. Only the two calls are
    # forwarded, using the same functional contracts on both sides.
    base = partition.trip((c.HERE / "round_trip.rs").read_text())
    body = base[base.index("pub(crate) fn round_trip") :]
    body = change(body, "pub(crate) fn round_trip", "fn exchange")
    body = change(body, "x: &'a mut Vec<T, A>", "e: Entry<'a, T, A>")
    head, safety = body.split("safety_proof {")
    head = re.sub(r"\bx\b", "e.ptr", head)
    intro = section(safety, "    let receiver =", "    open <vec::Vec<T, A>>.own(t, ?init);")
    safety = change(
        safety,
        intro,
        """    let x = e.ptr;
    begin_entry::<'a, T, A>(t, e);
    assert ghost_cell::<lifetime_t>(?key, _);
    assert *x |-> ?init;""",
    )
    safety = change(safety, "    open_points_to(&(*x).buf);\n    close_points_to(x);\n", "")
    end = section(safety, "    assert *x |-> ?last;", "    leak full_borrow('a, receiver);")
    safety = change(safety, end, "    finish_entry('a, t, x, key);")
    safety = change(
        safety,
        "    match x.push_within_capacity(value) {",
        """    let x = e.ptr;
    match offer(Entry { ptr: x, local: PhantomData }, value) {""",
    )
    safety = change(
        safety, "let popped = x.pop();", "let popped = take_last(Entry { ptr: x, local: PhantomData });"
    )
    return head + "safety_proof {" + safety


def controls():
    # Keep the wrong-result control focused on the exact returned value.
    # ManuallyDrop prevents the implicit cleanup of the lost option from
    # failing before the functional postcondition is reached.
    join = "vec::join_spare(id.lft, p, n, cap);"
    whole = "assert Vec(t, v0, ?id, ?p, ?cap, ?n);"
    close = "close_ref_mut_own::<'a, T>(t, ptr);"
    update = "ghost_cell_mutate(key, need::<T>(id.lft, n + 1, cap));"
    for label, fn, old, new, reason in (
        (
            "wrong_static",
            "offer",
            close,
            close.replace("'a", "'static"),
            "No matching heap chunks: full_borrow(lft_of('static_typeid)",
        ),
        ("stale_cap", "offer", update, update.replace("n + 1", "n"), "Cannot prove round_trip::need("),
        (
            "second_slot",
            "offer",
            close,
            close + "\n                assert points_to_at_lft(id.lft, ptr, value);",
            "No matching heap chunks: points_to_at_lft<T>",
        ),
        (
            "unwind_tail",
            "offer",
            join + "\n            assert thread_token",
            "assert thread_token",
            "No matching heap chunks: array_at_lft_<T>",
        ),
        (
            "pop_restore",
            "take_last",
            "vec::rejoin_last(t, id.lft, p, n, xs);",
            "",
            "No matching heap chunks: array_at_lft<T>",
        ),
        (
            "pop_owner",
            "take_last",
            "finish_entry('a, t, x, key);",
            "",
            "No matching heap chunks: [_q_a]lifetime_token(",
        ),
        (
            "full_expiring",
            "offer",
            whole,
            whole
            + "\n    if n == cap && n > 0 && std::mem::size_of::<T>() != 0 { assert lifetime_inclusion('a, id.lft) == true; }",
            "Cannot prove lifetime_inclusion(",
        ),
        (
            "pop_full",
            "take_last",
            whole,
            whole
            + "\n    if n == cap && n > 0 && std::mem::size_of::<T>() != 0 { assert n == 0 || lifetime_inclusion('a, id.lft); }",
            "Cannot prove n = 0 || lifetime_inclusion(",
        ),
        (
            "max_full",
            "offer",
            whole,
            whole + "\n    assert (std::mem::size_of::<T>() != 0 || n < usize::MAX) == true;",
            "Cannot prove !(sizeof(T_typeid) = 0) || n < 18446744073709551615",
        ),
        (
            "max_insert",
            "offer",
            update,
            "assert n + 1 < usize::MAX;\n                " + update,
            "Cannot prove (n + 1) < 18446744073709551615.",
        ),
    ):
        yield label, fn, [(old, new)], True, reason
    coverage = "lifetime_inclusion('static, id.lft) ||\n            lifetime_inclusion('a, id.lft)"
    prepare = "record_open('a, t, e.ptr);"
    record = "record_open(k, t, x);"
    for label, fn, old, new, reason in (
        (
            "any_lifetime",
            "same_duration",
            coverage,
            "true",
            "Cannot prove lifetime_inclusion(lft_of('a_typeid), round_trip::need(",
        ),
        (
            "static_support",
            "same_duration",
            "vec::static_outlives('a);",
            "",
            "Cannot prove lifetime_inclusion(",
        ),
        (
            "always_allocator",
            "same_duration",
            prepare,
            prepare + "\n    assert lifetime_inclusion('a, lft_of_type::<A>()) == true;",
            "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))",
        ),
        (
            "parent",
            "record_closed",
            record,
            record + "\n    assert lifetime_inclusion(k, lft_of_type::<A>()) == true;",
            "Cannot prove lifetime_inclusion(k, lft_of_type(A_typeid))",
        ),
        (
            "bad_key",
            "begin_entry",
            "open recorded::<T, A>(t, e.ptr, key)();",
            "open recorded::<T, A>(t, e.ptr, key + 1)();",
            "[_]round_trip::recorded(",
        ),
        (
            "no_update",
            "finish_entry",
            "ghost_cell_mutate(key, need::<T>(id.lft, n, cap));",
            "",
            "== round_trip::need(",
        ),
        (
            "skip_open",
            "observe",
            "//@ local_entry::<'s, T, A>('s, t, e);",
            "",
            "No matching heap chunks: round_trip::Entry_own(",
        ),
        (
            "lost_parent",
            "inspect",
            "//@ end_reborrow(k, 'a, parent);",
            "",
            "No matching heap chunks: full_borrow(",
        ),
        (
            "long_child",
            "inspect",
            "//@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<A>());",
            "",
            "Cannot prove lifetime_inclusion(",
        ),
        (
            "stale_item",
            "exchange",
            "ghost_cell_mutate(key, next);",
            "assert true;",
            "Cannot prove item == replacement",
        ),
        (
            "wrong_result",
            "exchange",
            "Returned { original, popped }",
            "let _lost = core::mem::ManuallyDrop::new(popped); Returned { original, popped: None }",
            "= std::option::Option::Some(replacement)",
        ),
    ):
        yield label, fn, [(old, new)], False, reason


def mutate(case):
    label, fn, changes, _, _ = case
    root = Path("entry_bad_" + label)
    shutil.copytree("partition_unwind", root)
    path = root / partition.CLIENT
    code = path.read_text()
    begin = code.index(("fn " if fn in FUNCTIONS else "lem ") + fn + "<")
    end = code.index("\n}", code.index("\n{\n", begin)) + 2
    new = code[begin:end]
    for old, replacement in changes:
        new = change(new, old, replacement)
    path.write_text(code[:begin] + new + code[end:])
    c.audit_assumptions(str(root))
    return root, "round_trip::" + fn


FUNCTIONS = ("offer", "take_last", "exchange", "inspect", "observe")


def selected(tree, log):
    names = (
        "Entry_own_mono",
        "record_open",
        "record_closed",
        "begin_entry",
        "finish_entry",
        "local_entry",
        "same_duration",
    )
    for fn in (*names, *FUNCTIONS):
        c.check_body(
            log, "round_trip::" + fn, safe=fn == "Entry_own_mono" or fn in FUNCTIONS and fn != "observe"
        )
    src = Path(tree, partition.CLIENT).read_text()
    for name in (c.POP, c.PUSH):
        old = closed.method(Path("verified", closed.VEC).read_text(), name)
        for unwind in (False, True):
            stamp = qualify(partition.post(old, unwind).replace("self", "x"))
            c.require(src.count(stamp) == 1, "Review the full assertions of the Entry wrappers")
            line = src[: src.index(stamp)].count("\n") + 1
            event = f"{tree}/{partition.CLIENT}({line},13-19): Executing statement"
            count = log.count(event)
            c.require(
                count == (int(tree.endswith("_unwind")) if unwind else 2),
                f"Review {name} full assertion in {tree} at line {line}, got {count} visits",
            )
    print("Selected both Entry wrappers, all four assertions, exchange, inspection and borrow rules", tree)


def compare_clients(left, right, panic):
    calls = {
        "offer": "::push_within_capacity(",
        "take_last": "::pop(",
        "inspect": "observe::<T, A>(",
        "observe": "::len(",
    }
    for fn in FUNCTIONS:
        symbol = "round_trip::inspect" if fn == "inspect" else fn
        body = field.mir_function(right, symbol)
        c.require(body == field.mir_function(left, symbol), "Changed Entry MIR for " + fn)
        if fn == "exchange":
            for call in ("offer::<T, A>(", "core::mem::replace::<T>(", "take_last::<T, A>("):
                c.require(body.count(call) == 1, "Review exchange call " + call)
            drops = re.findall(
                r"\(cleanup\): \{\s*drop\((_\d+)\) -> \[return: bb\d+, unwind terminate\(cleanup\)\]", body
            )
            if panic == "unwind":
                c.require(
                    len(drops) == body.count("drop(") == 2
                    and "debug original => " + drops[0] + ";" in body
                    and "debug replacement => " + drops[1] + ";" in body,
                    "Review exchange cleanup",
                )
            else:
                c.require("drop(" not in body, "Review abort exchange")
        else:
            c.require(
                body.count(calls[fn]) == 1
                and body.count(" -> [") == 1
                and "drop(" not in body
                and "cleanup" not in body,
                "Review Entry call " + fn,
            )
    print("Matched the public calls and checked cleanup for the five Entry functions", panic)


def main():
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix="vf-entry-") as work:
        os.chdir(work)
        c.prepare()
        partition.build()
        root = Path("partition")
        with (root / partition.CLIENT).open("a") as out:
            out.write("\n" + client((root / closed.VEC).read_text()))
        c.audit_assumptions("partition")
        print("Entry uses ordinary storage, public Vec prototypes use conditional backing. No -allow_assume.")
        partition.verify("abort", outcomes=6, check_extra=selected)
        lifetime = partition.verify("unwind", outcomes=6, check_extra=selected)
        # Reuse the production-body mutations and symbolic boundary checks.
        targets = [
            case for case in partition.controls(lifetime) if case[1] in (c.POP, c.PUSH) and not case[3]
        ]
        extra = list(controls())
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(partition.compare, "abort", check_extra=compare_clients)
            jobs = [pool.submit(partition.compare, "unwind", check_extra=compare_clients)]
            jobs.extend(pool.submit(partition.reject, case, prepare=mutate) for case in extra)
            jobs.extend(pool.submit(partition.reject, case) for case in targets)
            abort.result()
            jobs.append(pool.submit(partition.bad_refinement))
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"Entry checks passed, {len(targets)} target controls, {len(extra)} Entry controls, one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
