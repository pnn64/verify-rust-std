#!/bin/bash
# Compare the additional loan contract with copies of production push.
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
from functional import add_copy
from indexed import change, section
from repros.deferred import LOAN, PUSH, VEC, stage

tool = str(Path(os.environ["VERIFAST_HOME"]) / "bin/refinement-checker")


def original(covariant):
    # The check uses the same clients on both sides. Only the two production
    # modules change. Project each body before introducing its extra name.
    name = "covariant" if covariant else "ordinary"
    if covariant:
        c.project("original", name, c.SELECTED)
    else:
        c.fixed_parameters("original", name, clients=False)
    path = Path(name, VEC)
    code = path.read_text()
    if not covariant:
        code = add_copy(code, "Vec", c.PUSH, False)
        code = change(code, "self.vf_as_mut_ptr()", "self.as_mut_ptr()")
        code = change(code, "self.buf.vf_capacity()", "self.buf.capacity()")
    exact = section(code, PUSH, "\n    } }")
    path.write_text(change(code, exact, exact + "\n\n" + change(exact, PUSH, LOAN)))


def refine(pair):
    (name, args) = pair
    after = name + "_" + args.split("=")[-1]
    before = after + "_original"
    shutil.copytree(after, before)
    for module in c.MODULES:
        shutil.copyfile(Path(name, module), Path(before, module))
    log = c.run("Refinement " + after, [tool, "--verbose", "1", "--rustc-args", args,
                before + "/lib.rs", after + "/lib.rs"])
    c.require("No refinement errors found" in log, log[-3000:])
    expected = [c.VEC + "deferred_push"]
    for prefix, methods in c.SELECTED.values():
        for method in methods:
            expected.append(prefix + method)
            if name == "covariant" or method == c.PUSH:
                expected.append(prefix + "vf_" + method)
    for fn in expected:
        c.require(f"Checking function body {fn}\n" in log, "Missing refinement of " + fn)
    count = 2 if name == "covariant" else 1
    c.require(log.count("Entering inlined call of vec::" + c.MAXIMUM) == count,
              "Review slice limit refinement")
    print(after, "refined the public targets, all checked copies and accessors")


with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    c.prepare()
    jobs = []
    for covariant in (False, True):
        original(covariant)
        name = "covariant" if covariant else "ordinary"
        for unwind in (False, True):
            args = c.UNWIND_ARGS if unwind else c.ARGS
            stage(name + "_" + args.split("=")[-1], covariant, unwind)
            jobs.append((name, args))
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(refine, jobs))
    os.chdir(c.HERE)
PY
