#!/bin/bash
# Diagnose the two different failures of a no-unwind proof for NonNull::cast.
# No declaration or contract from this experiment enters the Vec proofs.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u - <<'PY'
from pathlib import Path
import os
import re
import tempfile

import check as c
from indexed import change, section

vf = Path(os.environ["VERIFAST_HOME"]) / "bin/verifast"
verify = [str(vf), "-verbose", "1", "-rustc_args", c.UNWIND_ARGS]
rustc = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib",
         "-C", "overflow-checks=yes", "-Zmir-opt-level=2", "-Zinline-mir=yes",
         "-Zinline-mir-threshold=1000", "--emit=mir"]

# Inspect the actual source for this checkout, specializing only the input
# to NonNull<u8>, as used by RawVecInner. Retain the generic target T.
source = (c.LIBRARY.parents[1] / "core/src/ptr/non_null.rs").read_text()
method = section(source, "pub const fn cast<U>(self) -> NonNull<U> {", "\n    }")
expr, = [line.strip() for line in method.splitlines()[1:-1] if line.strip() and not line.strip().startswith("//")]
c.require(expr == "unsafe { transmute(self.as_ptr() as *mut U) }", "Review the cast implementation")
expr = expr.replace("self.", "p.").replace("*mut U", "*mut T").replace("transmute(", "core::mem::transmute(")
api = (c.HERE / "repros/cast.rs").read_text()
direct = change(api, "p.cast()", expr)
constructor = change(direct, "core::mem::transmute(", "NonNull::new_unchecked(")
null = change(constructor, "p.as_ptr() as *mut T", "core::ptr::null_mut::<T>()")

simple = """    bb0: {
        _0 = copy _1 as core::ptr::NonNull<T> (Transmute);
        return;
    }"""
guarded = """    bb0: {
        _3 = copy _1 as *mut () (Transmute);
        _2 = NonNull::<T>::new_unchecked::precondition_check(move _3) -> [return: bb1, unwind unreachable];
    }

    bb1: {
        _0 = copy _1 as core::ptr::NonNull<T> (Transmute);
        return;
    }"""

with tempfile.TemporaryDirectory() as work:
    for label, code, error in (
        ("api", api, "Cannot prove false."),
        ("direct", direct, "Type mismatch. Actual: *T. Expected: std::ptr::NonNull<T>."),
        ("constructor", constructor, None),
        ("null", null, "Cannot prove !(get_pointer_address(null_pointer) = 0)."),
    ):
        file = label + ".rs"
        Path(work, file).write_text(code)
        for level in ("0", "3"):
            cmd = [*rustc, "-C", "opt-level=" + level, file, "-o", "cast.mir"]
            c.run(f"rustc {label} opt-level={level}", cmd, cwd=work)
            if label == "null":
                continue
            mir = Path(work, "cast.mir").read_text()
            body, = re.findall(r"^fn cast\(_1: NonNull<u8>\) -> NonNull<T> \{(.*?)^\}", mir, re.M | re.S)
            if label == "api":
                c.require("(inlined NonNull::<u8>::cast::<T>)" in body, "Cast not inlined")
            blocks = body[body.index("    bb0:"):].rstrip()
            expected = guarded if label == "constructor" and level == "0" else simple
            c.require(blocks == expected, label + "\n" + blocks)

        log = c.run("VeriFast " + label, [*verify, file], cwd=work, negative=error is not None)
        if error is None:
            c.require("0 errors found" in log and "inconsistency" not in log, log[-1600:])
            c.check_body(log, "cast", safe=False)
            print(log.strip().splitlines()[-1])
        else:
            first = next((s for s in log.splitlines() if ": error:" in s), "")
            c.require(error in first and "Verifying function 'cast'" in log, log[-1600:])
            if label == "null":
                c.require("req ptr as usize != 0;" in log and "Verifying call" in log, log[-1600:])
            print(first)
print("Checked the cast, source expression, constructor comparison and null control.")
PY
