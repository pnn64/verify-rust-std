#!/bin/bash
# Diagnose implicit destruction in pinned VeriFast. No generated contract
# from this script is imported by a Vec proof.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u - <<'PY'
from contextlib import chdir
from pathlib import Path
import re
import subprocess
import tempfile

import check as c
from functional import GHOST
from indexed import change, section
from repros.closed import BIN

source = (c.HERE / "repros/drop_edges.rs").read_text()
names = ("implicit", "explicit", "assign", "exchange")
rustc = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split()]
vf = [str(BIN / "verifast"), "-rustc_args", c.UNWIND_ARGS, "-verbose", "1"]

with tempfile.TemporaryDirectory(prefix="vf-drop-edges-") as work:
    file = Path(work) / "drop_edges.rs"
    file.write_text(source)
    c.run("Compile the runtime witness", [*rustc, "--test", file.name, "-o", "witness"], cwd=work)
    result = c.run("Catch four panics", ["./witness"], cwd=work)
    c.require("1 passed; 0 failed" in result, result)
    mir = c.run("Inspect rustc cleanup", [*rustc, "--crate-type=lib", "-Zunpretty=mir", file.name], cwd=work)
    bodies = {fn: section(mir, "fn " + fn + "(", "\n}") for fn in names}
    c.require("drop(_1) -> [return: bb1, unwind continue]" in bodies["implicit"], "Review implicit drop")
    c.require("drop((*_1)) -> [return: bb1, unwind: bb2]" in bodies["assign"] and
              bodies["assign"].count("(*_1) = copy _2;") == 2 and
              re.search(r"bb2 \(cleanup\): \{\s*\(\*_1\) = copy _2;\s*resume;", bodies["assign"]),
              "Review assignment cleanup")
    for fn in ("explicit", "exchange"):
        c.require(re.search(r"core::mem::drop::<T>\(.*unwind continue\]", bodies[fn]), "Review explicit drop")
    c.require("core::mem::replace::<T>(" in bodies["exchange"], "Review replacement")
    print("Rustc preserves the assignment on cleanup. The runtime witness caught all four destructor panics.")

    log = c.run("Ordinary contracts", [*vf, file.name], cwd=work)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-1500:])
    for fn in names:
        c.check_body(log, fn, safe=True)
    print(log.strip().splitlines()[-1])
    for fn in names:
        original = section(source, "pub fn " + fn + "<", "//@ on_unwind_ens")
        clause = original + source.split(original, 1)[1].splitlines(keepends=True)[0]
        mutant = change(source, clause, original + " false;\n")
        c.require(GHOST.sub("", source) == GHOST.sub("", mutant), "Changed Rust body")
        file.write_text(mutant)
        proc = subprocess.run([*vf, file.name], cwd=work, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
        log = proc.stdout
        if proc.returncode == 0:
            c.require(fn in ("implicit", "assign") and "0 errors found" in log and "inconsistency" not in log,
                      "Unexpected successful no-unwind claim in " + fn)
            c.check_body(log, fn, safe=True)
            print("LIMITATION", fn, "accepted an incorrect no-unwind claim for an implicit destructor")
        else:
            first = next((line for line in log.splitlines() if ": error:" in line), "")
            c.require("Cannot prove false" in first and "//@ on_unwind_ens false;" in log
                      and ": note: Verifying function '" + fn + "'" in log, log[-1800:])
            print("Rejected the no-unwind claim in", fn)

    # Test the main driver's MIR guard on the real compiled Vec methods.
    # These are mutations of the checker's input, never verification inputs.
    with chdir(work):
        c.prepare()
        methods = c.mir("body_original", c.UNWIND_ARGS, copies=True)
    push, = methods["Vec", c.PUSH]
    pop, = methods["Vec", c.POP]
    for label, fn, altered in (
        ("extra drop", c.POP, pop[:-1] + "    drop(_2) -> [return: bb1, unwind continue];\n}"),
        ("wrong argument", c.PUSH, change(push, "drop(_2)", "drop(_1)")),
        ("wrong unwind", c.PUSH, change(push, "unwind terminate(cleanup)", "unwind continue")),
        ("ordinary block", c.PUSH, change(push, "(cleanup): {\n        drop(_2)", ": {\n        drop(_2)")),
        ("missing drop", c.PUSH, change(push, "drop(_2)", "skip(_2)")),
    ):
        try:
            c.check_drop_edges(fn, altered, unwind=True)
        except SystemExit as exc:
            c.require(str(exc).startswith("Review "), str(exc))
            print("Rejected MIR mutation", label)
        else:
            raise SystemExit("Missed MIR mutation " + label)
PY
