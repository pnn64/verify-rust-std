#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B - <<'PY'
import os, re, shutil, tempfile
from pathlib import Path
import check


def caller_mir(tree, args):
    log = check.run("Safe caller " + tree + " " + args.split()[-1],
                    ["rustc", "+nightly-2026-09-25", *args.split(), "-Zunpretty=mir",
                     "--crate-type=lib", "lib.rs"], cwd=tree)
    check.direct.compare_mir(log, unwind=args == check.UNWIND_ARGS)
    callers = {}
    for name in ("safe_reborrow", "round_trip", "use_reference", "use_values"):
        bodies = re.findall(r"^fn " + name + r"\(.*?^}", log, re.S | re.M)
        check.require(len(bodies) == 1, "Missing or ambiguous " + name + " in " + tree)
        callers[name] = bodies[0]
    return callers


with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    check.prepare()
    # All four safe clients must compile on the original declarations.
    # Compare their complete MIR including unwind cleanup, without normalization.
    check.add_client_result("original")
    check.add_round_trip("original")
    shutil.copyfile("proof/reborrow.rs", "original/reborrow.rs")
    with open("original/lib.rs", "a") as source:
        source.write("\nmod reborrow;\n")
    slot = check.direct.callers()
    for tree in ("original", "proof"):
        Path(tree, "slot.rs").write_text(slot)
        with open(tree + "/lib.rs", "a") as source:
            source.write("\nmod slot;\n")
    for args in (check.ARGS, check.UNWIND_ARGS):
        callers = caller_mir("original", args)
        check.require(callers == caller_mir("proof", args), "Different safe caller MIR")
        if args == check.UNWIND_ARGS:
            for name in ("safe_reborrow", "round_trip"):
                check.require(callers[name].count("drop(") == 2, "Review cleanup drops in " + name)
    print("Identical MIR for all four safe callers in both panic modes, including cleanup")

    shutil.copyfile(check.HERE / "repros/variance_loans.rs", "original/variance_loans.rs")
    with open("original/lib.rs", "a") as source:
        source.write("\nmod variance_loans;\n")
    rustc = ["rustc", "+nightly-2026-09-25", "--edition", "2024", "-Awarnings",
             "--emit=metadata", "--crate-type=lib", "lib.rs"]
    check.run("By value", rustc, cwd="original")
    # Keep the new reference live through replacement and try to pop too soon.
    replace = "let original = core::mem::replace(slot, replacement);"
    check.require(slot.count(replace) == 2, "Review the direct callers")
    source = Path("original/slot.rs")
    source.write_text(slot.replace(replace, "let _ = x.pop(); " + replace, 1))
    log = check.run("Pop during slot use", rustc, cwd="original", negative=True)
    check.require("error[E0499]" in log and "let _ = x.pop();" in log and "slot.rs" in log, log)
    source.write_text(slot)
    log = check.run("Exclusive loans", rustc + ["--cfg", "shorten_loan"],
                    cwd="original", negative=True)
    check.require(log.count("mutable references are invariant") == 2, log)
    with open("body_proof/loans.rs", "a") as out:
        out.write("\n" + (check.HERE / "repros/loan_traits.rs").read_text())
    rustc.append("--error-format=short")
    check.run("Shorten, Send and replace through Loan", rustc, cwd="body_proof")
    log = check.run("Invalid Loan uses", rustc + ["--cfg", "invalid_view"],
                    cwd="body_proof", negative=True)
    for ty in ("T", "A"):
        check.require(f"error[E0277]: `{ty}` cannot be sent between threads safely" in log, log)
    check.require("error: lifetime may not live long enough" in log and
                  "error[E0499]: cannot borrow `*v` as mutable" in log, log)
    print("Rejected lifetime extension, missing Send bounds and premature reborrowing")
    log = check.run("Invalid reborrows", rustc + ["--cfg", "invalid_reborrow"],
                    cwd="body_proof", negative=True)
    check.require("function was supposed to return data with lifetime `'b`" in log and
                  "returning data with lifetime `'a`" in log and
                  "error[E0499]: cannot borrow `*view` as mutable" in log, log)
    print("Rejected an escaping slot and an overlapping reborrow of the same view")
    os.chdir(check.HERE)
PY
