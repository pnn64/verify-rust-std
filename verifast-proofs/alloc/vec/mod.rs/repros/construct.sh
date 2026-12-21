#!/bin/bash
# Check the construction client and isolate the remaining cleanup obligation.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u - "$@" <<'PY'
import os
from pathlib import Path
import sys
import tempfile

import check as c
from repros import modular

tool = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
client = (c.HERE / "repros/construct.rs").read_text()
parts = (c.HERE / "repros/cleanup.rs").read_text()
bounds = """
fn carried<'a, 'r, T, A: Allocator>(_: &'a mut Vec<'r, T, A>) {
    fn require<'k, B: 'k>() {}
    fn order<'x, 'y: 'x>() {}
    order::<'a, 'r>();
    require::<'r, A>();
    require::<'a, A>();
}
"""


def check_implicit_drop():
    path = Path("implicit_drop.rs")
    opened = (c.HERE / "repros/implicit_drop.rs").read_text()
    closed = opened.replace("<T>.own(currentThread, v.data)", "<Header<T>>.own(currentThread, v)")
    closed = "".join(line for line in closed.splitlines(keepends=True) if not line.startswith("    //@"))
    c.require(c.indexed.GHOST.sub("", opened).split() == c.indexed.GHOST.sub("", closed).split(),
              "The implicit drop comparison changed executable code")
    flags = [tool, "-verbose", "1"]
    unwind = [*flags, "-rustc_args", c.UNWIND_ARGS, str(path)]
    for label, code, command in (
        ("Closed header with unwind", closed, unwind),
        ("Open header with abort", opened, [*flags, *c.ABORT, str(path)]),
    ):
        path.write_text(code)
        log = c.run(label, command)
        c.require("0 errors found" in log and "inconsistency" not in log, log[-2000:])
        for name in ("inside", "outside"):
            c.check_body(log, name, safe=False)
        print(log.strip().splitlines()[-1])
    log = c.run("Open header with unwind", unwind, negative=True)
    c.require(": error: No matching heap chunks: own(Header_type_info(T_typeid))(currentThread, x)" in log and
              "thread_token(?t) &*& *to_drop |-> ?v &*& <T>.own(t, v)" in log and
              ": note: Verifying function 'outside'" in log, log[-2000:])


def stage(tree, *, local):
    c.add_guard("plain", tree, c.BOUND)
    c.indexed.add_index(tree, c.HERE, c.SELECTED["Vec"][1], c.BOUND)
    path = Path(tree) / "indexed_client.rs"
    original = path.read_text()

    # Supply the exact split resources from the call. The extra pure facts
    # are available from the initial Vec ownership in the safe prototype.
    clause = c.indexed.section(original, "on_unwind_ens ", ";")
    unwind = clause.removeprefix("on_unwind_ens ").replace("currentThread", "t")
    code = c.indexed.change(parts, "// ROUND_TRIP_UNWIND", unwind)
    with (Path(tree) / "indexed.rs").open("a") as out:
        out.write("\n" + code)
        if local:
            out.write("\n" + client)

    # Require the safe client to close the same predicate on its actual
    # unwind path. Its functional contract and Rust implementation stay intact.
    before = "    open_points_to(&(*x).buf);"
    proof = c.indexed.change(original, before, """    assert array_at_lft(aid0.lft, p0, n0, ?xs0);
    assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0, ?spare0);
""" + before)
    old = c.indexed.section(proof, "            assert Vec(t, ?v0,",
                            "close Vec(t, w, aid, base, capacity, size - 1);\n            }")
    proof = c.indexed.change(proof, old, """            close indexed::failed::<'r, T, A>(t, x, init, aid0, p0, cap0, n0, xs0, spare0, replacement);
            indexed::recover::<'r, T, A>(t, x);""")
    c.require(proof.partition("safety_proof")[0] == original.partition("safety_proof")[0] and
              c.indexed.GHOST.sub("", proof) == c.indexed.GHOST.sub("", original), "Unexpected client change")
    path.write_text(proof)
    c.audit_assumptions(tree)


def positive(log, *, local):
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    for name in (c.indexed.METHOD + c.PUSH, c.indexed.METHOD + c.POP, "indexed_client::round_trip"):
        c.check_body(log, name, safe=True)
    for name in ("build", "finish", "recover", "cleanup"):
        c.check_body(log, "indexed::" + name, safe=False)
    if local:
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
        for name in ("construct", "scoped_use"):
            c.check_body(log, "indexed::" + name, safe=False)
    else:
        # Count both recovery branches, both exits of drop_in_place for
        # each branch and the pending result's cleanup on a panic in drop.
        for name, count in (("recover", 2), ("cleanup", 4), ("finish", 3)):
            body = log.partition(f"Verifying function 'indexed::{name}'")[2].split("Verifying function '", 1)[0]
            c.require(body.count("Executing return statement") == count, "Review paths in " + name)
    print(log.strip().splitlines()[-1])


with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    c.require(sys.argv[1:] in ([], ["--small"]), "Usage: bash repros/construct.sh [--small]")
    check_implicit_drop()
    if sys.argv[1:]:
        os.chdir(c.HERE)
        sys.exit(0)
    c.prepare()
    c.fixed_parameters("verified", "plain", clients=False)
    stage("build", local=True)
    c.abort_outcomes("build", ("vec/mod.rs", 4), ("raw_vec/mod.rs", 3), ("reborrow.rs", 1),
                     ("round_trip.rs", 1), ("indexed.rs", 4), ("indexed_client.rs", 1))
    flags = [tool, "-skip_specless_fns", "-verbose", "1"]
    log = c.run("Construct and use", [*flags, *c.ABORT, "build/lib.rs"])
    positive(log, local=True)

    # The Rust compiler should see both links in the lifetime chain.
    # Dropping A from the marker must lose the inner bound.
    path = Path("build/indexed.rs")
    code = path.read_text() + bounds
    path.write_text(code)
    rustc = ["rustc", "+nightly-2026-09-25", *c.ARGS.split(), "--error-format=short",
             "--emit=metadata", "--crate-type=lib", "lib.rs"]
    c.run("Rust region chain", rustc, cwd="build")
    path.write_text(c.indexed.change(code, "PhantomData<fn(&'r A) -> &'r A>",
                                    "PhantomData<fn(&'r ()) -> &'r ()>"))
    log = c.run("No allocator index", rustc, cwd="build", negative=True)
    line = code[:code.index("    require::<'r, A>();")].count("\n") + 1
    c.require(f"indexed.rs:{line}:5: error[E0309]" in log and "`A` may not live long enough" in log, log[-2000:])

    stage("cleanup", local=False)
    c.import_constant("cleanup")
    verify = [*flags, *c.UNWIND, "cleanup/lib.rs"]
    positive(c.run("Construction and cleanup pieces", verify), local=False)
    modular.check(tool)

    path = Path("cleanup/indexed.rs")
    baseline = path.read_text()
    for label, old, new, diagnostic in (
        ("Missing push restoration", "restore_header::<'r, T, A>(x, 1, before);", "",
         "No matching heap chunks: [h]points_to<raw_vec::RawVec<T, A>>(field_ptr(x,"),
        ("Missing pop retirement", "retire_last(t, id.lft, p, len, cap);", "",
         "No matching heap chunks: array_at_lft<T>(get_std::alloc::alloc_id_t_lft(id), p, n, xs)"),
        ("Unchanged spare after pop", "tail_ == cons(some(replacement), tail(spare))", "tail_ == spare",
         "Cannot prove cons(some(nth((len - 1), prefix)), rest) = spare"),
    ):
        path.write_text(c.indexed.change(baseline, old, new))
        log = c.run(label, verify, negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        c.require(diagnostic in error and ": note: Verifying function 'indexed::recover'" in log, log[-3000:])
        print(error)

    # Restore the positive baseline and add the stack-local caller. Require
    # precisely the outstanding failure at the implicit drop on call unwind.
    path.write_text(baseline + "\n" + client)
    c.audit_assumptions("cleanup")
    log = c.run("Construct with unwind", verify, negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require("No matching heap chunks: [h]points_to<raw_vec::RawVec<T, A>>" in error and
              "field_ptr(x_addr, indexed::Vec_type_info(" in error and
              "thread_token(?t) &*& *to_drop |-> ?v &*& <T>.own(t, v)" in log and
              ": note: Verifying function 'indexed::construct'" in log, log[-4000:])
    print(error)
    os.chdir(c.HERE)
PY
