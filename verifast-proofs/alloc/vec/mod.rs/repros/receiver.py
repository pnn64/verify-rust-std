"""Reindex an existing borrow at the same pointer and use the recovered loan."""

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
from repros import closed, local, pending

HERE = Path(__file__).resolve().parent
CLIENT = "slot.rs"
VEC = closed.VEC
MODES = ("abort", "unwind")


def client(source):
    # Reuse the two ordinary safe clients, including the parent restoration
    # after pop and the child restoration after either return from exchange.
    calls = local.module(local.target(source), "independent")
    pre = calls[:calls.index("unsafe fn forward")]
    callers = calls[calls.index("fn exchange"):]
    failure = section(callers, "on_unwind_ens thread_token(currentThread) &*&", ";").split("&*&", 1)[1].strip()
    helper = change((HERE / "receiver.rs").read_text(), "PUSH_FAILURE", re.sub(r"\bx\b", "b.ptr", failure))
    contract = section(helper, "/*@\nreq thread_token(?t)", "/*@\nsafety_proof").removesuffix("/*@\nsafety_proof")
    helper = change(helper, "// ATTACH_CONTRACT", contract.rstrip().replace("b.ptr", "x"))
    step = "        //@ let_lft 'access = func_lft;"
    callers = change(callers, step, step + "\n        //@ name_borrow::<'access, T, A>('a, t, x);")
    callers = change(callers, "forward/*@::<T, A, 'access>@*/", "attach/*@::<'a, 'access, T, A>@*/")
    return pre + helper + "\n" + callers


def stage():
    c.prepare()
    c.fixed_parameters("verified", "base", clients=False)
    root = Path("receiver")
    shutil.copytree("base", root)
    lib = root / "lib.rs"
    for old in ("round_trip", "reborrow"):
        lib.write_text(change(lib.read_text(), "\nmod " + old + ";", ""))
        (root / (old + ".rs")).unlink()
    vec = root / VEC
    source = vec.read_text()
    vec.write_text(closed.private_push(closed.project_methods(source, "independent"), True))
    c.indexed.add_index("receiver", c.HERE, c.SELECTED["Vec"][1], c.BOUND)
    index = root / "indexed.rs"
    text = change(index.read_text(), "use crate::vec::" + c.MAXIMUM + ";", "")
    index.write_text(change(text, c.MAXIMUM + "::<T>()", "crate::vec::" + c.MAXIMUM + "::<T>()"))
    (root / CLIENT).write_text(client(source))
    with lib.open("a") as out:
        out.write("mod slot;\n")
    c.audit_assumptions("receiver")
    pending.baseline("receiver", "production", "original")
    path = Path("production", CLIENT)
    call = "x.push_within_capacity(input.take().unwrap())"
    path.write_text(change(path.read_text(), "unsafe { " + call.replace("x.", "x.vf_") + " }", call))
    for panic in MODES:
        folder = "receiver_" + panic
        shutil.copytree(root, folder)
        if panic == "abort":
            c.abort_outcomes(folder, (VEC, 3), ("raw_vec/mod.rs", 3), ("indexed.rs", 4),
                             ("indexed_client.rs", 1), (CLIENT, 3))
        else:
            c.import_constant(folder)
        c.audit_assumptions(folder)


def verify(panic):
    tree = "receiver_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run(tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            private = name == c.PUSH
            c.check_body(log, prefix + ("vf_" if private else "") + name, safe=not private)
    for name in c.SELECTED["Vec"][1]:
        c.check_body(log, c.indexed.METHOD + name, safe=True)
    for name in ("existing", "Borrowed_own_mono", "deliver", "exchange", "use_plain"):
        c.check_body(log, "slot::" + name, safe=True)
    for name in ("name_value", "forget_value", "name_borrow", "read_index", "restore_receiver",
                 "attach", "end_child", "recover"):
        c.check_body(log, "slot::" + name, safe=False)
    for name in ("indexed::give_index", "indexed::remove_index", "vec::ordinary_receiver", "vec::grant",
                 "vec::defer_slot", "vec::unwind_push", "vec::unwind_pop"):
        c.check_body(log, name, safe=False)
    print(tree, log.strip().splitlines()[-1])


def refine(panic):
    tree = "receiver_" + panic
    before = tree + "_original"
    pending.baseline(tree, before, "fixed")
    vec = Path(before, VEC)
    vec.write_text(closed.private_push(vec.read_text(), False))
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    log = c.run("Refinement " + tree, [str(closed.BIN / "refinement-checker"), *c.REFINE[1:], args,
                                      before + "/lib.rs", tree + "/lib.rs"])
    c.require("No refinement errors found" in log, log[-2000:])
    indexed = (c.indexed.METHOD.replace("'r", "'_"), c.SELECTED["Vec"][1])
    for prefix, names in (*c.SELECTED.values(), indexed, (c.VEC, ("vf_" + c.PUSH,))):
        for name in names:
            fn = prefix + name
            c.require("Checking function body " + fn + "\n" in log, "Missing refinement " + fn)
    c.require(log.count("Entering inlined call of vec::" + c.MAXIMUM) == 2, "Missing scalar refinement")
    print(tree, "refined the public methods, indexed methods, accessors and private push")


def controls():
    bound = "lifetime_inclusion('a, lft_of_type::<A>()) == true"
    remove = "    indexed::remove_index::<'r, T, A>(t, v);"
    yield "no_remove", "forget_value", remove, ""
    restore = "        open True();\n        name_value::<'r, T, A>(t, x);"
    yield "no_inverse", "read_index", restore, "        open True();"
    stamp = "name_borrow::<'r, T, A>('a, t, x);"
    yield "header_alias", "existing", stamp, stamp + "\n        //@ assert *x |-> _;"
    yield "invent_bound", "existing", stamp, stamp + "\n        //@ assert " + bound + ";"
    read = "        //@ read_index::<'r, T, A>('a, t, x);"
    yield "borrow_twice", "existing", read, read + "\n" + read
    close = "restore_receiver::<T, A>('a, t, x);"
    yield "no_restore", "existing", close, "assert true;"
    yield "no_receipt", "existing", "lifetime_token_trade_back(part, ka);", "assert true;"
    grant = "vec::grant::<T, A>('a, 'r, t, p);"
    yield "no_grant", "deliver", grant, "assert true;"
    yield "too_long", "deliver", grant, grant.replace("'r", "'a")
    yield "slot_alias", "deliver", grant, grant + "\n            //@ assert *x |-> _;"
    prove = "name_borrow::<'access, T, A>('a, t, x);"
    yield "no_index", "exchange", prove, "assert true;"
    yield "outer_bound", "exchange", prove, prove + "\n        //@ assert " + bound + ";"
    yield "live_parent", "use_plain", "    //@ end_child('a, local, receiver, q);", ""
    yield "lost_cleanup", "recover", "vec::unwind_push(t, x, k, q/2);", ""


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    actual = closed.rustc("receiver_" + panic, args)
    production = closed.rustc("production", args)
    c.check_constant(actual)
    for code in (production, actual):
        for op in (c.POP, c.PUSH):
            pattern = r"^fn vec::<impl at [^\n]+>::" + op + r"\(_1: &mut vec::Vec<.*?^}"
            block, = re.findall(pattern, code, re.S | re.M)
            c.check_drop_edges(op, block, unwind=panic == "unwind")
            if code is actual and op == c.PUSH:
                copy, = re.findall(pattern.replace("::" + op, "::vf_" + op), code, re.S | re.M)
                c.require(block == copy.replace("::vf_", "::"), "Private push changed MIR")
    # Only the one private method name can differ in these five callers.
    for name, calls, cleanup in (
        ("existing", ("_0 = copy _1;",), 0),
        ("deliver", ("::push_within_capacity(", "-> Result<&mut T, T>"), 1),
        ("attach", ("deliver::<'_, '_, T, A>(",), 0),
        ("exchange", ("attach::<'_, '_, T, A>(", "core::mem::replace::<T>("), 3),
        ("use_plain", ("exchange::<T, A>(", "::pop("), 4),
    ):
        head = "fn " + name + "("
        body = section(actual, head, "\n}")
        if name == "deliver":
            body = change(body, "::vf_push_within_capacity(", "::push_within_capacity(")
        c.require(body == section(production, head, "\n}"), "Production caller differs in " + name)
        for call in calls:
            c.require(body.count(call) == 1, "Review " + call + " in " + name)
        if panic == "unwind":
            drops = re.findall(r"\(cleanup\): \{\s*drop\(.+?unwind terminate\(cleanup\)", body)
            c.require(len(drops) == cleanup, "Review cleanup in " + name)
    print(panic, "matched all five clients to public Rust calls and the private push to its method")


def variance(tree):
    # The internal dump attribute reports the inferred variances as errors.
    # Check every reported span, including the actual receiver's type.
    dest = Path(tree + "_traits")
    shutil.copytree(tree, dest)
    vector = "[T: +, A: +]" if tree == "production" else "[T: o, A: o]"
    expected = {
        CLIENT: ("struct Borrowed<'a, 'r, T, A: Allocator>", "['a: +, 'r: o, T: o, A: o]"),
        VEC: ("pub struct Vec<T,", vector),
        "raw_vec/mod.rs": ("pub(crate) struct RawVec<T,", vector),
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
    print(tree, "Vec and RawVec", vector, "Borrowed covariant only in the actual borrow lifetime")


def rustc_controls():
    root = Path("overlap")
    shutil.copytree("production", root)
    path = root / CLIENT
    code = change(path.read_text(), "let original = core::mem::replace(slot, replacement);",
                  "let _overlap = x.pop(); let original = core::mem::replace(slot, replacement);")
    path.write_text(code)
    log = c.run("Borrow check", ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(),
                "--crate-type=lib", "--emit=metadata", "--error-format=short", "lib.rs"], cwd=root, negative=True)
    c.require(re.search(r"slot\.rs:.*error\[E0499\].*cannot borrow .* as mutable", log), log[-1500:])
    print("Rustc rejected using the receiver before the returned slot")


def reject(test):
    label, fn, old, new = test
    c.mutate_ghost("receiver_unwind", label, CLIENT, (old, new))
    c.audit_assumptions(label)
    erased = [c.indexed.GHOST.sub("", Path(folder, CLIENT).read_text()).split() for folder in ("receiver_unwind", label)]
    c.require(erased[0] == erased[1], "Changed Rust body in " + label)
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"]
    log = c.run(label, cmd, negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    outer = "lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))"
    named = "full_borrow(lft_of('a_typeid), slot::named(typeid_of_lft("
    reason = {
        "no_remove": "[_]indexed::ordinary<T, A>(t, v)",
        "no_inverse": "slot::named('r_typeid, T_typeid, A_typeid, t, x)()",
        "header_alias": "points_to_<vec::Vec<T, A>>(x, _)",
        "invent_bound": "Cannot prove " + outer,
        "borrow_twice": named + "lft_of_type(A_typeid))",
        "no_restore": "full_borrow(lft_of('a_typeid), vec::Vec_full_borrow_content(",
        "no_receipt": "lifetime_token(func_lft)",
        "no_grant": "full_borrow(lft_of('r_typeid), @(@(full_borrow_content(T_typeid), t), p))",
        "too_long": "Cannot prove sizeof(T_typeid) = 0 || " + outer,
        "slot_alias": "points_to_<vec::Vec<T, A>>(get_slot::Borrowed_ptr(b), _)",
        "no_index": named + "func_lft)",
        "outer_bound": "Cannot prove " + outer,
        "live_parent": "full_borrow(lft_of('a_typeid), receiver)",
        "lost_cleanup": "[q]lifetime_token(lifetime_intersection(parent, local))",
    }[label]
    if not reason.startswith("Cannot prove"):
        reason = "No matching heap chunks: " + reason
    c.require(reason in first and ": note: Verifying function 'slot::" + fn + "'" in log, log[:2300])
    print("Rejected", label, "in slot::" + fn)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    print("The initial comparison input includes the ordinary Rust bound. Neither receiver proof enables assumptions.")
    tests = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        variance_checks = [pool.submit(variance, tree) for tree in ("production", "receiver_unwind")]
        overlaps = pool.submit(rustc_controls)
        list(pool.map(compare, MODES))
        for check in [*variance_checks, overlaps]:
            check.result()
        refinements = [pool.submit(refine, panic) for panic in MODES] if workers > 2 else []
        # The abort run verifies the scalar helper before the unwind run uses it.
        for panic in MODES:
            verify(panic)
        if refinements:
            for check in refinements:
                check.result()
        else:
            list(pool.map(refine, MODES))
        list(pool.map(reject, tests))
    print(f"Existing receiver passed both proofs, both refinements and {len(tests)} negative checks.")


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-receiver-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
