#!/bin/bash
# Isolated verifier limitation. Do not include this claim in a proof crate.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u - <<'PY'
from pathlib import Path
import tempfile
import os

import check as c
from functional import GHOST

source = c.HERE / "repros/struct_size.rs"
tool = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
with tempfile.TemporaryDirectory() as work:
    # Rust witnesses a zero-sized, aligned wrapper with drop glue.
    c.run("Compile layout witness", ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(),
          "--test", str(source), "-o", "witness"], cwd=work)
    result = c.run("Check layout", ["./witness", "--exact", "tests::zero_sized_destructor"], cwd=work)
    c.require("1 passed; 0 failed" in result, result)
    text = source.read_text()
    case = "std::mem::size_of::<Wrapped<T>>() > 0"
    c.require(text.count(case) == 1, "Review the struct diagnostic")
    generic = text.replace(case, "std::mem::size_of::<T>() > 0")
    c.require(GHOST.sub("", text) == GHOST.sub("", generic), "Changed Rust source")
    path = Path(work) / "generic.rs"
    path.write_text(generic)
    for flags in (c.ABORT, ["-rustc_args", c.UNWIND_ARGS]):
        cmd = [tool, "-verbose", "10", *flags]
        log = c.run("Generic positive-size claim", [*cmd, str(path)], negative=True)
        c.require("Cannot prove 0 < sizeof(T_typeid)" in log and
                  ": note: Verifying function 'positive'" in log, log[-1200:])
        log = c.run("Expected false positive on the wrapper", [*cmd, str(source)])
        c.check_body(log, "positive", safe=False)
        c.require("Redux: Axiom Wrapped_size_limits triggered" in log and
                  "inconsistency" not in log and "0 errors found" in log, log[-1200:])
        print("Reproduced the unsupported positive-size conclusion in", flags[-1].split()[-1])
print("Diagnostic only. Rust refutes the accepted wrapper claim. The generic claim was rejected.")
PY
