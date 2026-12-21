"""Check recovery of an opaque storage fraction through a closed slot loan."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import shutil
import tempfile
import resource
import time

import check as c
from functional import GHOST
from indexed import change, section
from repros import closed, closed_slot as slot, field, frame, partition

HERE = Path(__file__).resolve().parent
VEC, CLIENT = slot.VEC, slot.CLIENT


def vector(code):
    old = "    exists::<real>(?f) &*& support::<T>(storage, cap, f)();"
    code = change(code, old, "    exists::<i32>(?tag) &*& deposit::<T>(storage, cap, tag)();")
    proof = (HERE / "deposit.rs").read_text().split("/*@\n")[1].removesuffix("@*/\n")
    anchor = "// The exact client keeps half the record"
    code = change(code, anchor, proof + "\n" + anchor)
    old = section(code, "lem activate_slot<T>", "\n}")
    rule = old.replace("f: real", "tag: i32")
    rule = rule.replace("support::<T>(storage, cap, f)", "deposit::<T>(storage, cap, tag)")
    rule = change(rule, "let held = receipt(storage, p, f);", "let held = held_for(storage, p, tag);")
    rule = change(
        rule, "open deposit::<T>(storage, cap, tag)();",
        """open deposit::<T>(storage, cap, tag)();
        assert [1/2]ghost_cell::<real>(tag, ?f);
        open support::<T>(storage, cap, f)();""",
    )
    rule = change(
        rule, "close receipt::<T>(storage, p, f)();",
        "close receipt::<T>(storage, p, f)();\n        close held_for::<T>(storage, p, tag)();",
    )
    rule = change(
        rule, "open receipt::<T>(storage, p, f)();",
        """open held_for::<T>(storage, p, tag)();
            assert [1/2]ghost_cell::<real>(tag, ?f);
            open receipt::<T>(storage, p, f)();""",
    )
    rule = change(
        rule, "close deposit::<T>(storage, cap, tag)();",
        "close support::<T>(storage, cap, f)();\n            close deposit::<T>(storage, cap, tag)();",
    )
    code = change(code, old, rule)
    code = frame.span(
        code, "    fund::<T>(id.lft, cap, 'static", "    close backing::<T>(id.lft, cap)();",
        """    let tag = reserve::<T>(id.lft, cap, 'static, 1/2);
    leak claim::<T>(id.lft, cap, 'static, 1/2, tag);
    close exists(tag);
""",
    )
    code = change(code, "trade::<T>(id.lft, cap, lft_of_type::<A>(), q, _)",
                  "claim::<T>(id.lft, cap, lft_of_type::<A>(), q, _)")
    code = frame.span(
        code, "    fund::<T>(id.lft, cap, r, q);", "    close backing::<T>(id.lft, cap)();",
        "    let tag = reserve::<T>(id.lft, cap, r, q);\n    close exists(tag);\n",
    )
    old = section(code, "lem lend_slot<T, A>", "\n}")
    rule = change(old, "open exists::<real>(?f);", "open exists::<i32>(?tag);")
    rule = change(rule, "support::<T>(aid.lft, capacity, f)", "deposit::<T>(aid.lft, capacity, tag)")
    rule = change(rule, "close exists(f);", "close exists(tag);")
    rule = change(rule, slot.PUBLIC, PUBLIC)
    code = change(code, old, rule)
    proof = (HERE / "deposit_return.rs").read_text().split("/*@\n")[1].removesuffix("@*/\n")
    return change(code, rule, rule + "\n\n" + proof)


PUBLIC = slot.PUBLIC.replace(", f,", ", tag,")
TRACKED = slot.TRACKED.replace(", fraction,", ", tag,")
FUND = "let tag = vec::reserve::<T>(id.lft, cap, func_lft, 1/2);"
REPAY = "vec::redeem::<T>(id.lft, cap, func_lft, 1/2, tag);"


def client(code):
    code = frame.span(
        code, slot.FUND, "            //@ let key = create_ghost_cell(value);",
        FUND + "\n            //@ let guard = vec::deposit::<T>(id.lft, cap, tag);\n",
    )
    code = change(code, slot.TRACKED, TRACKED)
    code = change(code, slot.REPAY, REPAY)
    template = (HERE / "deposit_client.rs").read_text()
    push = closed.method(Path("verified", VEC).read_text(), c.PUSH)
    unwind = section(push, "on_unwind_ens", ";").replace("self", "view.ptr").replace("struct_Vec_padding", "vec::struct_Vec_padding")
    unwind = change(
        unwind, "array_at_lft_(id.lft, p + n, cap - n, spare)",
        "array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare) &*&\n"
        "        vec::saved_tail(id.lft, p, n, cap, rest)",
    )
    return code + "\n" + change(template, "PUSH_UNWIND", unwind)


def build():
    slot.build()
    for name, method in ((VEC, vector), (CLIENT, client)):
        path = Path("partition", name)
        before = path.read_text()
        after = method(before)
        if name == VEC:
            c.require(GHOST.sub("", before) == GHOST.sub("", after), "Changed non-ghost Vec bytes")
        else:
            c.require(slot.tokens(before) + slot.tokens((HERE / "deposit_client.rs").read_text()) ==
                      slot.tokens(after), "Changed Rust callers")
        for banned in ("full_borrow_at_lft_to_full_borrow", "frac_borrow_lft_incl"):
            c.require(banned not in after, "Review " + banned)
        path.write_text(after)
    c.audit_assumptions("partition")


def compared(left, right, panic):
    body = field.mir_function(right, "update")
    c.require(body == field.mir_function(left, "update"), "Changed update MIR")
    for call in ("::push_within_capacity(", "core::mem::replace::<T>("):
        c.require(body.count(call) == 1, "Review " + call)
    if panic == "unwind":
        drops = re.findall(r"\(cleanup\): \{\s*drop\((_[0-9]+)\)", body)
        c.require(
            body.count("drop(") == 1 and len(drops) == 1 and "debug replacement => " + drops[0] + ";" in body,
            "Review update cleanup",
        )
    else:
        c.require("drop(" not in body, "Review abort drops")
    print("Matched update MIR, both calls and cleanup", panic)


ISSUE = "vec::issue(local, func_lft, 1/2, t, view.ptr, n);"
COLLECT = "vec::collect(local, t, view.ptr);"
GIVE = "activate_slot(k, id.lft, cap, tag, t, p + n, false, 0);"
REDEEM = "redeem::<T>(id.lft, cap, r, q, tag);"
JOIN = "vec::join_spare(aid.lft, base, size, capacity);"


def selected(tree, log):
    for name in ("move_zst_cell", "fund", "repay", "reserve", "redeem", "plain_owner",
                 "supported_owner", "issue", "collect"):
        c.check_body(log, "vec::" + name, safe=False)
    c.check_body(log, "round_trip::update", safe=True)
    rule = section(Path(tree, VEC).read_text(), "lem activate_slot<T>", "\n}")
    c.require("lifetime_token(k)" not in rule and "lifetime_inclusion(" not in rule, "Review activation")
    # Require repayment in both clients. Neither may recover the
    # function token by proving just the branch that needs no loan.
    for file, statement, expected in (
        (VEC, PUBLIC, 1),
        (VEC, GIVE, 2),
        (VEC, REDEEM, 1),
        (VEC, "assert actual == expected;", 1),
        (CLIENT, FUND, 1),
        (CLIENT, TRACKED, 2),
        (CLIENT, REPAY, 2),
        (CLIENT, ISSUE, 1),
        (CLIENT, COLLECT, 2),
        (CLIENT, JOIN, int(tree.endswith("_unwind"))),
        (CLIENT, "assert lifetime_token(func_lft);", 2),
        (CLIENT, "assert [share]lifetime_token('a);", 2),
    ):
        code = Path(tree, file).read_text()
        stamps = list(re.finditer(re.escape(statement), code))
        c.require(len(stamps) == (2 if statement == "assert lifetime_token(func_lft);" else 1), statement)
        for stamp in stamps:
            line = code[: stamp.start()].count("\n") + 1
            event = re.escape(f"{tree}/{file}({line},") + r"[\d,-]+\): Executing statement"
            hits = len(re.findall(event, log))
            c.require(hits == expected, f"Expected {expected} visits to {statement}, got {hits}")
    print("Selected update, its safe prototype, both repayments and the amount check", tree)


def controls(lifetime):
    for case in partition.controls(lifetime):
        if case[0] not in ("early", "stale"):
            yield case
    for case in slot.controls(lifetime):
        if case[0] in ("early", "stale", "old_value", "early_end", "access", "extend",
                       "no_close", "half", "no_move", "second", "no_open", "no_inverse"):
            yield case
    # Deliberately erase the key, then try to get it or the amount back.
    # These are limits on what an arbitrary public owner can return.
    opening = "open deposit::<T>(storage, cap, tag)();"
    hide = """close exists(tag);
    close backing::<T>(storage, cap)();
    open backing::<T>(storage, cap)();
    open exists::<i32>(?other);
    """
    actual = opening + "\n    assert [1/2]ghost_cell::<real>(tag, ?actual);"
    end = "borrow_end(k, sep(frame, sep(cell, guard)));"
    held = "close held_for::<T>(storage, p, tag)();"
    missing = "No matching heap chunks: "
    for label, fn, edit, replacement, reason in (
        ("forgot", "redeem", opening, hide + "assert other == tag;\n    " + opening, "Cannot prove tag0 = tag"),
        ("different", "redeem", actual, hide + actual.replace("tag", "other"), "Cannot prove f = f0"),
        ("ticket", "reserve", "return tag;", "return tag + 1;", "vec::claim<T>(storage, cap, r, q, (tag + 1))"),
        ("amount", "reserve", "create_ghost_cell(f)", "create_ghost_cell(f/2)", "vec::support(T_typeid, storage, cap,"),
        ("modify", "redeem", opening, opening + "\n    ghost_cell_mutate::<real>(tag, 1/2);",
         missing + "ghost_cell<real>(tag, _)"),
        ("wrong_tag", "activate_slot", held, held.replace("tag", "tag + 1"), "[1/2]ghost_cell<real>((tag + 1), _)"),
        ("lost", "activate_slot", "full_borrow_split(k, owned, held);", "", "full_borrow(k, vec::held_for("),
        ("second_claim", "issue", GIVE, GIVE + "\n    assert claim::<T>(id.lft, cap, r, q, tag);",
         missing + "vec::claim<T>("),
        ("second_vec", "issue", GIVE, GIVE + "\n    assert *x |-> _;", "points_to_<vec::Vec<T, A>>(x, _)"),
        ("second_storage", "issue", GIVE, GIVE + "\n    assert deposit::<T>(id.lft, cap, tag)();",
         missing + "vec::deposit("),
        ("missing_end", "collect", " &*& [_]lifetime_dead_token(k)", "", "[_]lifetime_dead_token(k)"),
        ("repay_early", "collect", end, REDEEM + "\n    " + end, missing + "vec::deposit("),
        ("no_append", "collect", "append_slot(id.lft, p, n);", "", missing + "array_at_lft<T>("),
        ("no_owner", "collect", "foreach_append(xs, [later]);", "", missing + "foreach<T>(append(xs,"),
        ("double", "collect", REDEEM, REDEEM + "\n    " + REDEEM, missing + "vec::claim<T>("),
    ):
        yield label, fn, [(edit, replacement)], False, reason
    direct = "open_full_borrow(1, local, direct);"
    line = "\n            //@ "
    inspect = COLLECT + line + "open exists::<T>(?later);" + line
    token = missing + "lifetime_token(func_lft)"
    for label, old, new, reason in (
        ("caller_early", ISSUE, ISSUE + line + "assert *view.ptr |-> _;", "points_to_<vec::Vec<T, A>>("),
        ("caller_unpaid", ISSUE, ISSUE + line + "assert lifetime_token(func_lft);", token),
        ("caller_slot", direct, "assert *slot |-> _;" + line + direct, missing + "points_to_<T>("),
        ("caller_end", "end_lifetime(local);", "assert true;", "[_]lifetime_dead_token(local)"),
        ("caller_collect", COLLECT, "assert true;", token),
        ("caller_value", COLLECT, inspect + "assert later == replacement;", "Cannot prove later = replacement"),
        ("caller_stale", COLLECT, inspect + "assert later == value;", "Cannot prove later = value"),
        ("caller_offset", ISSUE, ISSUE.replace("view.ptr, n", "view.ptr, n + 1"), "((n + 1) + 1)"),
        ("caller_failure", "Err(Returned { original, popped: replacement })",
         "Err(Returned { original: replacement, popped: original })", "mk_returned::Returned(value, replacement)"),
        ("caller_panic", JOIN, "", missing + "array_at_lft_<T>("),
    ):
        yield label, "update", [(old, new)], label == "caller_panic", reason


def mutate(case):
    label, fn, edits, _, _ = case
    if fn not in ("reserve", "redeem", "issue", "collect"):
        return slot.mutate(case)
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
    with tempfile.TemporaryDirectory(prefix="vf-deposit-") as work:
        os.chdir(work)
        build()
        print("Checking opaque storage repayment without -allow_assume")
        partition.verify("abort", outcomes=3, check_extra=selected)
        lifetime = partition.verify("unwind", outcomes=3, check_extra=selected)
        cases = list(controls(lifetime))
        c.require(len({case[0] for case in cases}) == len(cases), "Duplicate mutation label")
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(partition.compare, "abort", check_extra=compared)
            unwind = pool.submit(partition.compare, "unwind", check_extra=compared)
            jobs = [pool.submit(partition.reject, case, prepare=mutate) for case in cases]
            abort.result()
            jobs.append(pool.submit(partition.bad_refinement))
            unwind.result()
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"Storage repayment passed, {len(cases)} VeriFast controls and one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
