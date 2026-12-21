#!/bin/bash
# Check that the proof cannot exclude ZST boundary cases just before return.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B -u - <<'PY'
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import tempfile

import check as c


def reject(case):
    label, method, anchor, claim = case
    shutil.copytree("body_proof", label)
    path = Path(label) / "vec/mod.rs"
    text = path.read_text()
    start = text.index("fn vf_" + method + ("(" if method == c.POP else "<'a>"))
    end = text.index("\n    } }", start)
    c.require(text.count(anchor, start, end) == 1, "Review the return in " + label)
    at = text.index(anchor, start)
    indent = text[text.rindex("\n", 0, at) + 1:at]
    c.require(indent.isspace(), "Expected the start of a statement in " + label)
    assertion = "//@ assert std::mem::size_of::<T>() != 0 || " + claim + ";"
    path.write_text(text[:at] + assertion + "\n" + indent + text[at:])
    log = c.run(label, [*flags, label + "/lib.rs"], negative=True)
    loc = f"{path}({text.count(chr(10), 0, at) + 1},"
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require(error.startswith(loc) and "Assertion might not hold." in error and
              "!(sizeof(T_typeid) = 0)" in error and assertion in log and
              f": note: Verifying function '{c.VEC}vf_{method}'" in log, log[-2500:])
    print(error)


with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    c.prepare()
    # Use the unmarked covariant copies. No imported contracts or local assumptions.
    tool = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
    flags = [tool, *c.COMMON[1:], *c.ABORT]
    log = c.run("Unchanged covariant bodies", [*flags, "-verbose", "1", "body_proof/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    for name in (c.POP, c.PUSH):
        c.check_body(log, c.VEC + "vf_" + name, safe=False)
    cases = (
        ("empty_pop", c.POP, "None\n        } else {", "n > 0"),
        ("max_pop", c.POP, "Some(last)", "n < usize::MAX"),
        ("last_push", c.PUSH, "Ok(unsafe { &mut *end })", "n + 1 < usize::MAX"),
        ("full_push", c.PUSH, "return Err(value);", "n < usize::MAX"),
    )
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(reject, cases))
    os.chdir(c.HERE)
PY
