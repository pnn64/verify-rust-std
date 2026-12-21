#!/bin/bash
# Test conditional covariance and an actual lifetime coercion in isolated crates.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u - <<'PY'
import os
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import tempfile
import time
import resource

import check as c
from repros import allocator_unwind, field

start = time.monotonic()

probes = c.HERE / "repros"
tool = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
abort = [tool, "-skip_specless_fns", *c.ABORT]
main = Path("body_proof")
vec, raw = c.MODULES


def clause(code, start):
    c.require(code.count(start) == 1, "Review " + start)
    return " ".join(code.split(start)[1].split(";", 1)[0].split())


def compare(module, ty, file, lemma):
    # Reuse the full resource definitions without registering a type
    # interpretation. Read only the statements from the pinned example.
    source = (c.HERE / "verified" / module).read_text()
    proof = (probes / file).read_text()
    own = clause(source, f"pred<T, A> <{ty}<T, A>>.own(").split(" = ", 1)[1]
    resources = clause(proof, f"pred {ty}_resources<T, A>(").split(" = ", 1)[1]
    c.require(resources == own, "Ownership predicate drift in " + file)

    ref = (c.CONTEXT.parent / "verified" / module).read_text()
    args = "<T0, T1, A0, A1>()"
    required = ref.split("lem " + ty + "_own_mono" + args)[1].split("\n{", 1)[0]
    required = required.replace(ty + "_own::<", ty + "_resources::<")
    actual = proof.split("lem " + lemma + args)[1].split("\n{", 1)[0]
    c.require(clause(actual, "req ").startswith(clause(required, "req ") + " &*& "),
              "Missing " + ty + " inputs")
    extra = " &*& prefix_decoder::<T0, T1>(t, v.len)" if ty == "Vec" else ""
    c.require(clause(actual, "ens ") == clause(required, "ens ") + extra,
              "Changed " + ty + " result")
    print("Matched", ty, "ownership definition and required upcast result")


def append(module, file):
    with (main / module).open("a") as out:
        out.write("\n" + (probes / file).read_text())


def add_lender(module, file):
    # The Rust cfg excludes the scoped caller with panic=unwind. Remove
    # its annotations as well, or they are parsed as standalone lemmas.
    code = (probes / file).read_text()
    guard = '#[cfg(panic = "abort")]'
    c.require(code.count(guard) == 1, "Review the abort boundary in " + file)
    for tree, part in ((main, code), (Path("body_unwind"), code.split(guard)[0])):
        with (tree / module).open("a") as out:
            out.write("\n" + part)


def check_rust():
    args = ["rustc", "+nightly-2026-09-25", *c.ARGS.split(), "-Zunpretty=mir", "--crate-type=lib", "lib.rs"]
    mir = c.run("Lender MIR", args, cwd=main)
    field.check_mir(main, mir, args, ("lend_raw", "scoped_raw", "lend_short", "existing",
                                     "shorten_round_trip", "lend_round_trip", "scoped_buffer", "through_allocator"))
    path = Path("public") / vec
    code = path.read_text()
    old = "fn lend_short<'a, 'b: 'a,"
    c.require(code.count(old) == 1, "Review the lifetime test")
    path.write_text(code.replace(old, "fn lend_short<'a, 'b,"))
    log = c.run("Unrelated allocator lifetimes", args, cwd="public", negative=True)
    c.require("lifetime may not live long enough" in log and "fn lend_short" in log
              and "consider adding the following bound: " in log and "'b: 'a" in log, log[-1600:])
    print("Rust requires the outer allocator borrow to outlive the returned one")


def verify(tree, flags):
    c.audit_assumptions(tree)
    log = c.run(tree, [*flags, "-verbose", "1", tree + "/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    for name in ("raw_vec::move_buffer", "raw_vec::move_spare", "raw_vec::move_raw_ownership",
                 "vec::move_allocator", "vec::move_allocator_ownership", "vec::move_owners",
                 "vec::move_prefix", "vec::move_vec", "vec::move_vec_ownership"):
        c.require(f"Verifying function '{name}'" in log, "Missing proof of " + name)
    field.verify(log, tree == "body_unwind")
    for name in ("round_trip::vf_round_trip", "vec::shorten", "vec::shorten_header", "vec::lend_short",
                 "vec::recover_allocator", "raw_vec::lend_raw"):
        c.check_body(log, name, safe=False)
    if tree == "body_proof":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
        for name in ("round_trip::shorten_round_trip", "round_trip::lend_round_trip",
                     "round_trip::scoped_buffer", "raw_vec::scoped_raw", "vec::existing"):
            c.check_body(log, name, safe=False)
        c.check_body(log, "loans::through_allocator", safe=True)
        print("Checked both round trips, recovery and the safe Loan caller")
    print("Checked conditional transport, allocator lending and both Rust coercions")
    print(log.strip().splitlines()[-1])
    return log


def reject(case):
    label, module, old, new, fn, expected, *source = case
    tree, flags = source or (main, abort)
    shutil.copytree(tree, label)
    path = Path(label) / module
    code = path.read_text()
    c.require(code.count(old) == 1 and old != new, "Review mutation " + label)
    path.write_text(code.replace(old, new))
    c.audit_assumptions(label)
    log = c.run(label, [*flags, label + "/lib.rs"], negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require(expected in error and f": note: Verifying function '{fn}'" in log, log[-4000:])
    print(error)


with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    c.prepare()
    compare(raw, "RawVec", "transport_raw.rs", "move_raw_ownership")
    compare(vec, "Vec", "transport.rs", "move_vec_ownership")
    append(raw, "transport_raw.rs")
    append(vec, "transport.rs")
    append(vec, "shorten.rs")
    shutil.copytree(main, "body_unwind")
    Path("body_unwind/loans.rs").write_text((c.HERE / "loans.rs").read_text())
    add_lender(raw, "lend_raw.rs")
    add_lender(vec, "lend_vec.rs")
    append("round_trip.rs", "shorten_round_trip.rs")
    append("round_trip.rs", "lend_call.rs")
    append("loans.rs", "lend_view.rs")
    field.install(main)
    check_rust()
    verify("body_proof", abort)
    c.import_constant("body_unwind")
    allocator_unwind.stage()
    field.install('body_unwind')
    unwind = [tool, "-skip_specless_fns", *c.UNWIND]
    allocator_unwind.check(tool, verify("body_unwind", unwind))

    cases = (
        ("unretired_slot", "round_trip.rs", "        vec::retire_last(t, id.lft, p, len, cap);", "",
         "round_trip::failure", "No matching heap chunks: array_at_lft_<T>", "body_unwind", unwind),
        ("lost_allocator", vec, "        recover_allocator(t, &(*buf).inner.alloc, id, b);", "",
         "vec::resume", "No matching heap chunks: raw_vec::RawVecInner_alloc<A>", "body_unwind", unwind),
        ("capacity", raw, "    (size == 0 || y.cap.as_inner() == x.cap.as_inner()) &&\n", "",
         "raw_vec::move_buffer", "Cannot prove cap = raw_vec::logical_capacity("),
        ("length", vec, "        upcast::<usize, usize>(v.len) == v.len &*&\n", "",
         "vec::move_vec_ownership", "upcast(get_vec::Vec_len(v)))) = get_vec::Vec_len(v)"),
        ("share", vec, " &*&\n    [_]std::alloc::Allocator_share('b, currentThread, v.buf.inner.alloc, id);", ";",
         "vec::shorten", "No matching heap chunks: [_]std::alloc::Allocator_share<A>"),
        ("swap", "round_trip.rs", "let out = unsafe { vf_round_trip(&mut w, value, replacement)",
         "let out = unsafe { vf_round_trip(&mut w, replacement, value)", "round_trip::shorten_round_trip",
         "cons(some(value), tail(spare))) == (n = cap ? spare : cons(some(replacement), tail(spare)))"),
        ("missing_share", raw, "    //@ std::alloc::share_Allocator_full_borrow_content_('b, t, owner, id);", "",
         "raw_vec::lend_raw", "No matching heap chunks: [_]std::alloc::Allocator_share<A>"),
        ("no_type", vec, "    produce_type_interp::<A>();", "",
         "vec::shorten_header", "No matching heap chunks: type_interp<A>()"),
        ("live_owner", "round_trip.rs", "            answer = pair.popped;",
         "            answer = pair.popped;\n            //@ assert *owner |-> ?too_soon;",
         "round_trip::scoped_buffer", "No matching heap chunks: points_to<A>(owner, _)"),
        ("short_owner", "round_trip.rs", "        //@ end_lifetime(inner);",
         "        //@ end_lifetime(inner);\n        //@ vec::recover_allocator(t, owner, id, b);",
         "round_trip::scoped_buffer", "No matching heap chunks: [_]lifetime_dead_token(lifetime_intersection(func_lft, outer))"),
        ("missing_owner", "round_trip.rs", "    //@ vec::recover_allocator(t, owner, id, b);", "",
         "round_trip::scoped_buffer", "No matching heap chunks: points_to<A>(owner, _)"),
        ("no_guard", "round_trip.rs", "let _retired = core::mem::ManuallyDrop::new(pair.original);",
         "let _retired = pair.original;", "round_trip::scoped_buffer", "No matching heap chunks: [1/2]vec::Vec_buf<"),
        ("swap_lent", "round_trip.rs", "answer = unsafe { through_field/*@::<'slot, 'a, T, A>@*/(&mut w, value, replacement)",
         "answer = unsafe { through_field/*@::<'slot, 'a, T, A>@*/(&mut w, replacement, value)", "round_trip::lend_round_trip",
         "cons(some(value), tail(spare))) == (n = capacity ? spare : cons(some(replacement), tail(spare)))"),
    )
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        checks = [pool.submit(field.refine, pair) for pair in (("body_proof", c.ARGS), ("body_unwind", c.UNWIND_ARGS))]
        checks.extend(pool.submit(reject, case) for case in cases)
        checks.extend(pool.submit(field.reject, case) for case in field.controls())
        for check in checks:
            check.result()

    # Supply layout, subtyping and ownership in the failed derivation.
    append(vec, "decoder.rs")
    c.audit_assumptions("body_proof")
    log = c.run("Derive byte compatibility", [*abort, "body_proof/lib.rs"], negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require("Assertion might not hold." in error and
              "of_u8s_(T1_typeid, bs) = some(upcast(x))" in error and
              ": note: Verifying function 'vec::derive_decoder'" in log, log[-4000:])
    print(error)
    os.chdir(c.HERE)
    print(f"Transport passed in {time.monotonic() - start:.1f}s, "
          f"peak child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB")
PY
