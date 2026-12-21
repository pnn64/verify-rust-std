"""Keep one externally funded storage permit across both public calls and cleanup."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import shutil
import tempfile
import time
import resource

import check as c
from indexed import change, section
from repros import closed, closed_slot, deposit, field, frame, partition, scoped_entry as scoped
from repros.returning import erase

HERE = Path(__file__).resolve().parent
CLIENT = partition.CLIENT
VEC = partition.VEC
HEADER = scoped.HEADER
ACQUIRE = "let tag = prepare::<T>(aid0.lft, cap0, n0, 's, 1/8);"
RELEASE = "settle::<T>(aid0.lft, cap0, n0, 's, 1/8, tag);"
OPEN = """    open vec::backing::<T>(aid0.lft, cap0)();
    open exists::<i32>(?tag);
    close permit::<T>(aid0.lft, cap0, n0, tag);
"""
CLOSE = """    open permit::<T>(aid0.lft, cap0, n0, tag);
    close exists(tag);
    close vec::backing::<T>(aid0.lft, cap0)();
"""


def method(code, name):
    start = code.index("fn " + name + "<")
    end = code.index("\n}", code.index("\n{\n", start)) + 2
    return code[start:end]


def tagged(old):
    # The tag is supplied by the caller and must survive cleanup as well.
    tag = "permit::<T>(id.lft, cap, n, tag) &*&"
    code = change(old, "Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&",
                  "Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&\n    " + tag.replace("tag)", "?tag)"))
    code = change(code, "\nens thread_token", "\nens " + tag + " thread_token")
    return change(code, "\non_unwind_ens ", "\non_unwind_ens " + tag + "\n    ")


def worker(code):
    old = method(code, "round_trip")
    new = tagged(old)
    new = change(new, "    let outcome = call();", OPEN + "    let outcome = call();")
    new = change(new, "    assert *x |-> ?last;", CLOSE + "    assert *x |-> ?last;")
    new = frame.span(
        new, "            // Use an intersection", "            //@ let local =",
        "            // The caller has already funded the storage, independently of this loan.\n",
    )
    new = frame.span(
        new, "            //@ lifetime_inclusion_trans(func_lft", "            //@ let guard =",
        "            //@ open permit::<T>(id.lft, cap, n, tag);\n",
    )
    new = change(new, "            // fraction. Both lifetime tokens are back before pop.",
                 "            // deposit. The claim stays outside this function.")
    new = change(new, deposit.REPAY, "close permit::<T>(id.lft, cap, n, tag);")
    new = change(new, "            //@ assert lifetime_token(func_lft);\n", "")
    c.require("func_lft" not in new and "vec::reserve" not in new and "vec::redeem" not in new, "Local funding")
    c.require(closed_slot.tokens(old) == closed_slot.tokens(new), "Changed round trip")
    return change(code, old, new)


def wrapper(code):
    old = method(code, "keep_prefix")
    base = tagged(old)
    base = change(base, "view: Loan<'a, T, A>", "x: &'a mut Vec<T, A>").replace("view.ptr", "x")
    base = frame.span(
        base, "    let x = x;", "    // Expose the length equality",
        """    let receiver = Vec_full_borrow_content::<T, A>(t, x);
    lifetime_token_inv('a);
    open_full_borrow(_q_a/2, 'a, receiver);
    open Vec_full_borrow_content::<T, A>(t, x)();
    open <vec::Vec<T, A>>.own(t, ?init);
""",
    )
    base = change(
        base, "    let outcome = call();",
        "    open_points_to(&(*x).buf);\n    close_points_to(x);\n" + OPEN + "    let outcome = call();",
    )
    base = change(
        base, "    close contents::<T, A>(t, x)();",
        CLOSE + """    close <vec::Vec<T, A>>.own(t, retired);
    open_points_to(x);
    close_points_to(&(*x).buf);
    close Vec_full_borrow_content::<T, A>(t, x)();""",
    )
    code = frame.span(code, "// The view carries one &mut Vec", "fn keep_prefix<",
                      "// The wrapper passes the same permit and keeps the prefix outside the worker.\n")
    return change(code, old, base)


def variants(original):
    source = (HERE / "prepaid.rs").read_text()
    rules, adapter = source.split("// SAFETY: p must")
    adapter = "// SAFETY: p must" + adapter
    code = rules + "\n" + wrapper(worker(original))
    # Reuse the checked cast, option elimination, child loan rules and
    # caller pair. Only the implementation behind perform has changed.
    old = (scoped.HERE / "scoped_entry.rs").read_text()
    helpers = old.split("// SAFETY: p must")[0]
    callers = old.split("// CALLERS")[1]
    helper = (c.HERE / "reborrow.rs").read_text()
    helpers = change(helpers, "// CHILD", section(helper, "pred saved", "\n}"))
    helper = (scoped.HERE / "returning.rs").read_text()
    helpers = change(helpers, "// HELPERS", section(helper, "unsafe fn recast", "\n}") + "\n\n"
                     + section(helper, "unsafe fn unpack", "\n}"))
    code += "\n" + helpers
    # Derive the exact adapter contract from its single call.
    outer = method(code, "keep_prefix")
    contract = section(outer, "/*@\nreq thread_token", "\n/*@\nsafety_proof").removesuffix("\n/*@\nsafety_proof")
    contract = re.sub(r"\bp\b", "base", contract)
    contract = re.sub(r"\bx\b", "(p as *Vec<T, A>)", contract).replace("'a", "'s")
    contract = change(contract, "result.original == value &*& result.popped == Option::Some(replacement)",
                      "result.0 == value &*& result.1 == replacement")
    adapter = change(adapter, "// CONTRACT", contract)
    safety = section(original.split("fn keep_prefix")[1], "assert *x |-> ?init;",
                     "    assert foreach(original, own(t));\n    close contents").removesuffix("\n    close contents")
    safety = change(safety, section(safety, "            assert pair.original", "own(t, pair);"),
                    "            assert pair.0 == value;\n            assert pair.1 == replacement;")
    safety = change(safety, "    let outcome = call();",
                    """    vec::Vec_inv();
    lifetime_inclusion_trans('s, lft_of_type::<A>(), aid0.lft);
    """ + ACQUIRE + "\n    let outcome = call();")
    adapter = change(adapter, "// RESTORE", safety)
    head, body = adapter.split("unsafe fn perform")
    provider = code + head + "unsafe fn perform" + body + erase(callers)
    client = code + head + "unsafe fn perform" + erase(body) + callers
    c.require(erase(provider) == erase(client), "Different Rust sources")
    return provider, client


def stage():
    deposit.build()
    root = Path("partition")
    provider, client = variants((root / CLIENT).read_text())
    shutil.copytree(root, "caller")
    shutil.copyfile(scoped.HERE / HEADER, HEADER)
    for tree, source in (("partition", provider), ("caller", client)):
        Path(tree, CLIENT).write_text(source)
        c.audit_assumptions(tree)
    print("Ordinary loan with the claim outside both calls. No -allow_assume.")


def check_scoped(tree, log):
    caller = tree.startswith("caller_")
    unwind = tree.endswith("_unwind")
    src = Path(tree, CLIENT).read_text()

    def check(fn, normal, cleanup, safe=False):
        name = "round_trip::" + fn
        c.check_body(log, name, safe=safe)
        block = log.partition(f"Verifying function '{name}'")[2].split("Verifying function '", 1)[0]
        expected = cleanup if unwind else normal
        c.require(block.count("Executing return statement") == expected, "Review returns in " + name)

    def visit(fn, statement, normal, cleanup):
        body = method(src, fn)
        c.require(body.count(statement) == 1, "Review " + fn + " " + statement)
        line = src.count("\n", 0, src.index(body) + body.index(statement)) + 1
        site = re.escape(f"{tree}/{CLIENT}({line},")
        hits = len(re.findall(site + r"[\d,-]+\): Executing statement", log))
        expected = cleanup if unwind else normal
        c.require(hits == expected, f"Review {fn} line {line}, got {hits} visits instead of {expected}")

    for fn in ("reserve", "redeem", "fund", "repay", "plain_owner", "supported_owner"):
        c.check_body(log, "vec::" + fn, safe=False)
    check("prepare", 3, 3)
    check("settle", 3, 3)
    check("round_trip", 2, 6, True)
    check("keep_prefix", 1, 3, True)
    check("recast", 1, 1)
    check("unpack", 1, 3)
    check("end_child", 2, 2)
    visit("keep_prefix", "assert retired.buf == init.buf;", 2, 5)
    if caller:
        c.require("Verifying function 'round_trip::perform'" not in log, "Expected the checked interface")
        check("inside", 1, 12, True)
        check("scoped", 2, 24, True)
        visit("inside", "full_borrow_mono('b, func_lft", 1, 1)
        visit("scoped", "reborrow(k, 'a, receiver);", 2, 2)
        visit("scoped", "            end_child('a, local, receiver, q);", 0, 2)
        visit("scoped", "//@ end_child('a, local, receiver, q);", 2, 4)
        print("Checked the ordinary parent loan and both safe callers", tree)
    else:
        for name in ("inside", "scoped"):
            c.require(f"Verifying function 'round_trip::{name}'" not in log, "Unexpected caller " + name)
        check("perform", 1, 3, True)
        visit("perform", ACQUIRE, 1, 1)
        visit("perform", "assert pair.1 == replacement;", 1, 1)
        visit("perform", "vec::restore_header(x, 1, v0);", 0, 1)
        visit("perform", "vec::restore_header(r, 1/2, shorter);", 0, 1)
        visit("perform", "assert retired.buf == init.buf;", 1, 3)
        visit("perform", RELEASE, 1, 3)
        visit("perform", "assert [1/2]lifetime_token('s);", 1, 3)
        print("Checked one reservation and repayment on every exit of perform", tree)
    return check, visit


def selected(tree, log):
    check, visit = check_scoped(tree, log)
    for fn in ("issue", "collect"):
        c.check_body(log, "vec::" + fn, safe=False)
    check("update", 3, 5, True)
    for name in ("round_trip", "keep_prefix"):
        visit(name, "close permit::<T>(aid0.lft, cap0, n0, tag);", 1, 1)
        visit(name, "open permit::<T>(aid0.lft, cap0, n0, tag);", 2, 5)
    visit("round_trip", "open permit::<T>(id.lft, cap, n, tag);", 1, 1)
    visit("round_trip", deposit.TRACKED, 1, 1)
    visit("round_trip", "close permit::<T>(id.lft, cap, n, tag);", 1, 1)
    visit("update", deposit.ISSUE, 1, 1)
    visit("update", deposit.COLLECT, 2, 2)


def verify(panic):
    def run(base, count):
        c.require(Path(HEADER).read_bytes() == (scoped.HERE / HEADER).read_bytes(), "Different perform contract")
        return partition.verify(panic, outcomes=count, check_extra=selected, base=base, extra=scoped.interface())

    lifetime = run("partition", 4)
    c.require(run("caller", 5) == lifetime, "Different elided push lifetime")
    left, right = (Path(t + "_" + panic, CLIENT).read_text() for t in ("partition", "caller"))
    c.require(erase(left) == erase(right), "Different executable Rust in " + panic)
    return lifetime


def compare(left, right, panic):
    deposit.compared(left, right, panic)
    compare_scoped(left, right, panic)


def compare_scoped(left, right, panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    c.require(right == closed.rustc("caller_" + panic, args), "Different MIR between proof passes")
    calls = {
        "scoped": ("inside::<T, A>(",),
        "inside": ("perform::<'_, T, A, Vec<T, A>>(",),
        "perform": ("recast::<V, Vec<T, A>, T>(", "keep_prefix::<T, A>(", "unpack::<T>("),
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
    print("Identical MIR across both passes, checked calls and drops for five adapter and caller functions", panic)


def controls():
    for case in scoped.controls():
        if case[1] != "perform" or case[0] in ("pop_unwind", "push_unwind"):
            yield case
    permit = "permit::<T>(id.lft, cap, n, tag)"
    close = "close " + permit + ";"
    redeem = "vec::redeem::<T>(storage, cap, r, q, tag);"
    reserve = "let tag = vec::reserve::<T>(storage, cap, r, q);"
    backing = "vec::deposit::<T>(id.lft, cap, tag)()"
    stamp = "open permit::<T>(aid0.lft, cap0, n0, tag);"
    link = "lifetime_inclusion_trans('s, lft_of_type::<A>(), aid0.lft);"
    opening = "open_full_borrow(1/4, 's, receiver);"
    arg = "unsafe { &mut *ptr }, first, second"
    quarter = "[1/4]lifetime_token(lft_of('s_typeid))"
    missing = "No matching heap chunks: "
    lost = missing + "round_trip::permit<T>("
    credit = missing + "vec::deposit(T_typeid,"
    raw = "open plain::<'s, T, A, V>(t, p);"
    for label, fn, proto, old, new, reason in (
        ("no_relation", "perform", True, link, "", "Cannot prove n = cap || !(vec::needs_token("),
        ("spend", "perform", True, ACQUIRE, ACQUIRE + "\n    assert [1/4]lifetime_token('s);", quarter),
        ("borrow_all", "perform", True, opening, opening.replace("1/4", "1/2"), "[1/8]lifetime_token("),
        ("alias", "perform", True, raw, raw + "\n    assert *x |-> _;", "points_to_<vec::Vec<T, A>>(p, _)"),
        ("no_settle", "perform", True, RELEASE, "", quarter),
        ("wrong_settle", "perform", True, RELEASE, RELEASE.replace("tag);", "tag + 1);"), "cap, n, (tag + 1))"),
        ("double", "perform", True, RELEASE, RELEASE + "\n    " + RELEASE, lost),
        ("swap_in", "perform", False, arg, arg.replace("first, second", "second, first"), "vec::final_input<T>"),
        ("more_share", "perform", True, RELEASE, RELEASE.replace("1/8", "1/4"), missing + "round_trip::retained<T>"),
        ("no_deposit", "round_trip", False, "open " + permit + ";", "assert true;", credit),
        ("forged", "round_trip", False, close, close.replace("tag);", "tag + 1);"), "cap, (tag + 1))()"),
        ("duplicate", "round_trip", False, close, close + "\n            //@ assert " + backing + ";", credit),
        ("unknown_claim", "round_trip", False, close,
         close + "\n            //@ assert vec::claim::<T>(id.lft, cap, _, _, tag);", missing + "vec::claim<T>("),
        ("drop_before_pop", "round_trip", False, close, "leak " + backing + ";", lost),
        ("lost_tag", "round_trip", True, stamp, stamp.replace("tag);", "tag + 1);"), "[_]round_trip::permit<T>("),
        ("replace_permit", "keep_prefix", True, stamp, stamp.replace("tag);", "tag + 1);"), "[_]round_trip::permit<T>("),
        ("omit_reseal", "keep_prefix", True, "close vec::backing::<T>(aid0.lft, cap0)();", "", missing + "vec::backing("),
        ("swap_keep", "keep_prefix", False, "(x, value, replacement)", "(x, replacement, value)", "vec::final_input<T>"),
        ("no_reserve", "prepare", False, reserve, "let tag = 0;", credit),
        ("full_claim", "prepare", False, "close permit::<T>(storage, cap, n, 0);",
         "assert vec::deposit::<T>(storage, cap, 0)();\n        close permit::<T>(storage, cap, n, 0);", credit),
        ("no_redeem", "settle", False, redeem, "", missing + "[q]lifetime_token(r)"),
        ("half", "settle", False, redeem, redeem.replace(", q, tag", ", q/2, tag"),
         "vec::claim<T>(storage, cap, r, (q * 1/2), tag)"),
    ):
        yield label, fn, proto, old, new, reason
    for label, call in (("forget_push", "vec::restore_header(x, 1, v0);"),
                        ("forget_pop", "vec::restore_header(r, 1/2, shorter);")):
        drop = "\n                leak permit::<T>(aid0.lft, cap0, n0, tag);"
        yield label, "perform", True, call, call + drop, lost


def negative(case):
    label, fn, prototype, old, new, reason = case
    if fn not in ("prepare", "settle"):
        return scoped.negative(case)
    root = Path("scoped_bad_" + label)
    shutil.copytree("partition_unwind", root)
    path = root / CLIENT
    code = path.read_text()
    part = section(code, "lem " + fn + "<", "\n}")
    path.write_text(change(code, part, change(part, old, new)))
    scoped.reject(label, root, "round_trip::" + fn, prototype, reason)


def inherited(lifetime):
    for case in partition.controls(lifetime):
        if case[1] in (c.POP, c.PUSH) or case[0] in ("wrong_slot", "wrong_panic"):
            yield case
        elif case[0] == "panic_join":
            # With a full receiver the omitted join first leaves the
            # empty saved tail unconsumed in the prototype leak check.
            yield (*case[:-1], "Implementation leaks heap chunks: vec::saved_tail<T>(")
    for case in deposit.controls(lifetime):
        if case[0] in ("early", "stale", "old_value", "early_end"):
            yield case


def main():
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix="vf-prepaid-") as work:
        os.chdir(work)
        stage()
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(verify, "abort")
            unwind = pool.submit(verify, "unwind")
            abort.result()
            lifetime = unwind.result()
            targets = list(inherited(lifetime))
            extra = list(controls())
            labels = [case[0] for case in targets + extra]
            c.require(len(labels) == len(set(labels)), "Duplicate control")
            first = pool.submit(partition.compare, "abort", check_extra=compare)
            jobs = [pool.submit(partition.compare, "unwind", check_extra=compare)]
            jobs.extend(pool.submit(negative, case) for case in extra)
            jobs.extend(pool.submit(scoped.body_control, case) for case in targets)
            first.result()
            jobs.append(pool.submit(partition.bad_refinement))
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"External reservation passed, {len(labels)} VeriFast controls and one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
