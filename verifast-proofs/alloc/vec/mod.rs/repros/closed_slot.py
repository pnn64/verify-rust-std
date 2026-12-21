"""Verify the closed slot conversion and the exact replacement client."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import resource
import shutil
import tempfile
import time

import check as c
from functional import GHOST
from indexed import change, section
from repros import closed, frame, partition

HERE = Path(__file__).resolve().parent
VEC = partition.VEC
CLIENT = partition.CLIENT


def vector(code):
    rules = (HERE / "closed_slot.rs").read_text()
    prefix, owner = rules.split("@*/\n\n/*@")
    prefix = prefix.replace("/*@\n", "")
    owner = owner.removesuffix("@*/\n")
    # Keep the byte conversion. Replace all conversion paths that
    # needed the receiver token or an inclusion to the storage.
    code = frame.span(code, "// A temporary loan of a fraction", "// An inhabited zero-sized slot", "")
    code = frame.span(code, "// Each direction works for any owned contents", "// Keep the prefix separate", prefix)
    code = frame.span(code, "// Embed ordinary storage", "// Close an unchanged receiver", owner)
    original = section(code, "lem lend_slot<T, A>", "\n}")
    rule = change(original, "    open exists::<lifetime_t>(?r);\n", "")
    rule = change(rule, "            close exists(r);\n", "")
    rule = change(rule, "support::<T>(aid.lft, capacity, r, f)", "support::<T>(aid.lft, capacity, f)")
    rule = change(
        rule, "activate_slot(k, aid.lft, capacity, r, f, t, slot);",
        "activate_slot(k, aid.lft, capacity, f, t, slot, false, 0);",
    )
    return change(code, original, rule)


def client(code):
    # Both callers split their existing receiver token before opening.
    code = frame.span(code, "// One half records", "pred_ctor saved_vec", "")
    code = frame.span(
        code, "            // The slot loan ends locally", "            //@ assert points_to_at_lft",
        (HERE / "closed_slot_client.rs").read_text(),
    )
    for old, new in (
        (
            "req thread_token(currentThread) &*&",
            "req thread_token(currentThread) &*& [?share]lifetime_token('a) &*& 0 < share &*& share < 1 &*&\n   ",
        ),
        (
            "ens thread_token(currentThread) &*& *",
            "ens thread_token(currentThread) &*& [share]lifetime_token('a) &*& *",
        ),
        ("\non_unwind_ens", "\non_unwind_ens [share]lifetime_token('a) &*&"),
        (
            "    open_full_borrow(_q_a, 'a, receiver);",
            "    lifetime_token_inv('a);\n    open_full_borrow(_q_a/2, 'a, receiver);",
        ),
    ):
        c.require(code.count(old) == 2, "Review client " + old)
        code = code.replace(old, new)
    return code


def tokens(source):
    return re.sub(r"(?m)^[ \t]*//.*$", "", GHOST.sub("", source)).split()


def build():
    c.prepare()
    partition.build()
    for name, method in ((VEC, vector), (CLIENT, client)):
        path = Path("partition", name)
        before = path.read_text()
        after = method(before)
        c.require(tokens(before) == tokens(after), "Rust changed in " + name)
        if name == VEC:
            c.require(GHOST.sub("", before) == GHOST.sub("", after), "Changed non-ghost Vec bytes")
        for banned in ("full_borrow_at_lft_to_full_borrow", "frac_borrow_lft_incl"):
            c.require(banned not in after, "Review " + banned)
        path.write_text(after)
    c.audit_assumptions("partition")


PUBLIC = "activate_slot(k, aid.lft, capacity, f, t, slot, false, 0);"
TRACKED = "vec::activate_slot(k, id.lft, cap, fraction, t, slot, true, key);"
FUND = "vec::fund::<T>(id.lft, cap, func_lft, 1/2);"
REPAY = "vec::repay::<T>(id.lft, cap, func_lft, 1/2);"


def selected(tree, log):
    for name in ("move_zst_cell", "fund", "repay", "plain_owner", "supported_owner"):
        c.check_body(log, "vec::" + name, safe=False)
    rule = section(Path(tree, VEC).read_text(), "lem activate_slot<T>", "\n}")
    c.require("lifetime_token(k)" not in rule and "lifetime_inclusion(" not in rule, "Review activation")
    # Distinguish the untracked reference in the public proof from
    # the tracked reference used to prove exact replacement.
    for file, statement, expected in (
        (VEC, PUBLIC, 1),
        (CLIENT, FUND, 1),
        (CLIENT, TRACKED, 2),
        (CLIENT, REPAY, 2),
        (CLIENT, "assert lifetime_token(func_lft);", 2),
        (CLIENT, "assert [share]lifetime_token('a);", 2),
    ):
        code = Path(tree, file).read_text()
        c.require(code.count(statement) == 1, "Review " + statement)
        line = code[: code.index(statement)].count("\n") + 1
        event = re.escape(f"{tree}/{file}({line},") + r"[\d,-]+\): Executing statement"
        hits = len(re.findall(event, log))
        c.require(hits == expected, f"Expected {expected} visits to {statement}, got {hits}")
    print("Checked the closed conversion for both callers and the return of both tokens", tree)


def controls(lifetime):
    for case in partition.controls(lifetime):
        if case[0] not in ("early", "stale"):
            yield case
    # Mutate the checked implications as well as each use of the loan.
    convert = "full_borrow_implies(k, src, dst);"
    held = "leak full_borrow(k, held);"
    points = "open_points_to_at_lft(p, f);"
    marked = "close marked::<T>(storage, t, p, key)();"
    closing = "close_points_to_at_lft_token<T>(1, storage, p, f)"
    static = "lifetime_token(lft_of('static_typeid))"
    for label, old, new, reason in (
        ("access", convert, "assert [?q]lifetime_token(k);\n            " + convert, "[_]lifetime_token(k)"),
        (
            "extend", convert, convert + "\n            assert lifetime_inclusion(k, storage) == true;",
            "Cannot prove lifetime_inclusion(k, storage)",
        ),
        ("second", held, held + "\n            assert *p |-> ?copy;", "points_to<T>(p, _)"),
        (
            "receipt", held, held + "\n            assert close_points_to_at_lft_token(1, storage, p, f);",
            closing,
        ),
        ("no_inverse", "close_points_to_at_lft(p);", "", static),
        ("no_move", "move_zst_cell('static, storage, p);", "", "points_to_at_lft<T>(storage, p, v)"),
        ("no_open", points, "", "points_to<T>(p, _)"),
        ("no_close", "close receipt::<T>(storage, p, f)();", "", "vec::receipt(T_typeid, storage, p, f)()"),
        ("key", marked, marked.replace("key", "key + 1"), "[1/2]ghost_cell<T>((key + 1), v)"),
        ("half", points, "open_points_to_at_lft(p, f/2);", closing),
        ("lost", "full_borrow_split(k, owned, held);", "", "full_borrow(k, vec::receipt("),
    ):
        yield label, "activate_slot", [(old, new)], False, reason
    trade = "let f = lifetime_token_trade(r, q, storage);"
    for label, fn, old, new, reason in (
        (
            "trade", "fund", "lifetime_inclusion(r, storage) == true &*& ", "",
            "Cannot prove lifetime_inclusion(r, storage)",
        ),
        (
            "wrong_static", "fund", trade, trade.replace("storage", "'static"),
            "Cannot prove lifetime_inclusion(r, lft_of('static_typeid))",
        ),
        ("no_repay", "repay", "lifetime_token_trade_back(f, storage);", "", static),
        ("zst_move", "lend_zst", "move_zst_cell(storage, 'static, p);", "", "[dummy]lifetime_token(storage)"),
    ):
        yield label, fn, [(old, new)], False, reason

    end = "borrow_end(k, sep(frame, sep(cell, guard)));"
    access = "open_full_borrow(share, k, direct);"
    line = "\n            //@ "
    for label, old, new, reason in (
        ("early", end, "assert *x |-> _;" + line + end, "points_to_<vec::Vec<T, A>>(x, _)"),
        ("stale", "ghost_cell_mutate(key, next);", "assert true;", "Cannot prove v0 == replacement"),
        (
            "early_end", "end_lifetime(local);", end + line + "end_lifetime(local);",
            "lifetime_dead_token(lifetime_intersection(",
        ),
        ("overlap", access, "assert *slot |-> _;" + line + access, "points_to_<T>("),
        ("unpaid", REPAY, "assert true;", "No matching heap chunks: lifetime_token(func_lft)"),
        ("unfunded", FUND, "assert true;", "No matching heap chunks: vec::trade<T>("),
        (
            "unrelated", "lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);",
            "assert true;", "Cannot prove lifetime_inclusion(func_lft, get_std::alloc::alloc_id_t_lft(id))",
        ),
        ("unmarked", TRACKED, TRACKED.replace("true", "false"), "sep(vec::input_cell(T_typeid,"),
        (
            "old_value", "assert points_to_at_lft(id.lft, slot, next);",
            "assert points_to_at_lft(id.lft, slot, value);", "Cannot prove v1 == value",
        ),
        (
            "premature", TRACKED, TRACKED + line + "assert [share]lifetime_token('a);",
            "lifetime_token(lft_of('a_typeid))",
        ),
        (
            "link", TRACKED, TRACKED + line + "assert lifetime_inclusion(k, id.lft) == true;",
            "Cannot prove lifetime_inclusion(lifetime_intersection(",
        ),
    ):
        yield label, "round_trip", [(old, new)], False, reason


def mutate(case):
    label, fn, edits, _, _ = case
    if fn not in ("activate_slot", "fund", "repay", "lend_zst"):
        return partition.mutant(case)
    root = Path("bad_" + label)
    shutil.copytree("partition_unwind", root)
    path = root / VEC
    source = path.read_text()
    rule = section(source, "lem " + fn + "<", "\n}")
    ((old, new),) = edits
    path.write_text(change(source, rule, change(rule, old, new)))
    c.audit_assumptions(str(root))
    return root, "vec::" + fn


def main():
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix="vf-closed-slot-") as work:
        os.chdir(work)
        build()
        print("Checking the closed slot conversion without -allow_assume")
        partition.verify("abort", check_extra=selected)
        lifetime = partition.verify("unwind", check_extra=selected)
        cases = list(controls(lifetime))
        c.require(len({case[0] for case in cases}) == len(cases), "Duplicate mutation label")
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(partition.compare, "abort")
            unwind = pool.submit(partition.compare, "unwind")
            jobs = [pool.submit(partition.reject, case, prepare=mutate) for case in cases]
            abort.result()
            jobs.append(pool.submit(partition.bad_refinement))
            unwind.result()
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"Closed slot proofs passed, {len(cases)} VeriFast controls and one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
