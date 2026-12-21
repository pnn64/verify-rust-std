#!/bin/bash
# Diagnostic only. Compare the lifetime rules and isolate three open Vec obligations.
# No part of the positive proof invokes this script.
set -euo pipefail
cd "$(dirname "$0")/.."
. ./toolchain.sh
python3 -B - "$@" <<'PY'
import os
from pathlib import Path
import shutil
import sys
import tempfile

import check as c


def check_prefix(source, path, command):
    def reject(label, lemma, match, replacement, expected):
        c.require(source.count(match) == 1, "Review " + lemma)
        path.write_text(source.replace(match, replacement))
        log = c.run(label, command, negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        c.require(expected in error and f": note: Verifying function '{lemma}'" in log, log[-3000:])
        print(error)

    reject("Long borrow only", "shorten_slot",
           "    full_borrow_mono('b, 'a, <T>.full_borrow_content(t, p));", "",
           "No matching heap chunks: full_borrow(lft_of('a_typeid),")
    reject("First element only", "shorten_prefix",
           "    shorten_prefix::<'a, 'b, T>(t, k, s + 1, n - 1);", "",
           "No matching heap chunks: foreach<&'a mut T>")

    # Supply layout agreement just in this failing probe. The source
    # decoding comes from the initialized slot, not a pure premise.
    pre = "req points_to_at_lft(k, s, ?p)"
    layout = ("std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &*&\n"
              "        std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>()")
    c.require(source.count(pre) == 1, "Review the slot precondition")
    source = source.replace(pre, pre + " &*&\n        " + layout)
    before = "assert of_u8s_::<&'b mut T>(bs) == some(p);"
    reject("Decode shortened reference", "shorten_slot", before,
           before + "\n    " + before.replace("'b", "'a"),
           "Cannot prove of_u8s_(ref_mut_typeid('a_typeid, T_typeid), bs) = some(p)")


def check_regions():
    # Keep the executable Rust identical in all region probes.
    source = (c.HERE / "repros/regions.rs").read_text()
    path = Path("regions.rs")
    path.write_text(source)
    vf = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
    command = [vf, "-verbose", "1", "-rustc_args", c.UNWIND_ARGS, str(path)]
    context = "Function 'tagged': Function prototype implementation check"
    log = c.run("Named regions", command)
    c.require("0 errors found" in log and "inconsistency" not in log and context in log, log[-3000:])
    c.check_body(log, "tagged", safe=True)
    c.require("Verifying function 'borrowed_allocator'" in log, log[-3000:])
    c.require("Verifying function 'global_backing'" in log, log[-3000:])

    c.check_body(log, "shorter", safe=True)
    for lemma in ("shorten_slot", "shorten_prefix"):
        c.require(f"Verifying function '{lemma}'" in log, log[-3000:])
    print(log.strip().splitlines()[-1])
    check_prefix(source, path, command)

    step = "full_borrow_mono('b, 'a, <T>.full_borrow_content(currentThread, v));"
    c.require(source.count(step) == 1, "Review the element shortening proof")
    for op, term in (("size_of", "sizeof"), ("align_of", "alignof")):
        claim = f"assert std::mem::{op}::<&'a mut T>() == std::mem::{op}::<&'b mut T>();"
        path.write_text(source.replace(step, step + "\n    //@ " + claim))
        log = c.run("Shortened reference " + op, command, negative=True)
        missing = f"Cannot prove {term}(ref_mut_typeid('a_typeid, T_typeid)) = {term}(ref_mut_typeid('b_typeid, T_typeid))"
        c.require(any(": error:" in line and missing in line for line in log.splitlines())
                  and ": note: Verifying function 'shorter'" in log and claim in log, log[-3000:])

    reference = "lifetime_inclusion(lft_of_type::<&'a A>(), id.lft) == true"
    c.require(source.count(reference) == 1, "Review the allocator reference probe")
    path.write_text(source.replace(reference, reference + " &*& lifetime_inclusion('a, id.lft) == true"))
    log = c.run("Allocator reference lifetime", command, negative=True)
    missing = "Cannot prove lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id))"
    c.require(any(": error:" in line and missing in line for line in log.splitlines())
              and ": note: Verifying function 'borrowed_allocator'" in log, log[-3000:])

    global_type = "lft_of_type::<std::alloc::Global>()"
    c.require(source.count(global_type) == 1, "Review the Global allocator probe")
    path.write_text(source.replace(global_type, "'static"))
    log = c.run("Global storage lifetime", command, negative=True)
    missing = "Cannot prove lifetime_inclusion(lft_of('static_typeid), get_std::alloc::alloc_id_t_lft(std::alloc::Global_alloc_id))"
    c.require(any(": error:" in line and missing in line for line in log.splitlines())
              and ": note: Verifying function 'global_backing'" in log, log[-3000:])

    first = "    lifetime_inclusion('a, 'b) == true"
    second = "lifetime_inclusion('b, lft_of_type::<T>()) == true"
    c.require(source.count(first) == 1, "Review the named region probe")
    path.write_text(source.replace(first, first + " &*& " + second))
    log = c.run("Generic type lifetime", command, negative=True)
    missing = "Cannot prove lifetime_inclusion(lft_of('b_typeid), lft_of_type(T_typeid))"
    c.require(any(": error:" in line and missing in line for line in log.splitlines())
              and ": note: " + context in log, log[-3000:])
    print("Derived the region inclusion and reproduced the missing type inclusion")


def check_scoped():
    # Keep the actual caller lemmas. The example has no Vec or allocator model.
    source = (c.HERE / "repros/scoped.rs").read_text()
    shared = (c.HERE / "reborrow.rs").read_text().split("/*@", 1)[1].split("@*/", 1)[0]
    code = source.replace("#![no_std]", "#![no_std]\n/*@" + shared + "@*/")
    path = Path("scoped.rs")
    path.write_text(code)
    vf = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
    command = [vf, "-rustc_args", c.UNWIND_ARGS, str(path)]
    log = c.run("Child lifetime", [vf, "-verbose", "1", *command[1:]])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    c.check_body(log, "scoped", safe=True)
    for name in ("lend_allocator", "recover_allocator", "end_child"):
        c.require(f"Verifying function '{name}'" in log, "Missing proof of " + name)
    print(log.strip().splitlines()[-1])

    def reject(label, changed, expected):
        c.require(changed != code, "Review scoped.rs for " + label)
        path.write_text(changed)
        log = c.run(label, command, negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        c.require(expected in error and ": note: Verifying function 'scoped'" in log, log[-3000:])
        print(error)

    lend = "    //@ let part = lend_allocator(func_lft, k, ka);\n"
    check = "    //@ assert lifetime_inclusion(k, ka) == true;\n"
    c.require(code.count(lend + check) == 1 and code.count("func_lft, k, ka") == 2, "Review scoped.rs")
    reject("Before lending", code.replace(lend + check, check + lend),
           "Cannot prove lifetime_inclusion(lifetime_intersection(lft_of('a_typeid), local), lft_of_type(A_typeid))")
    reject("Widen to parent", code.replace(check, check.replace("(k, ka)", "('a, ka)")),
           "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))")
    # Lending for the parent really would give the child inclusion. Closing
    # the child cannot return that loan while the parent remains alive.
    parent = code.replace("func_lft, k, ka", "func_lft, 'a, ka")
    reject("Repay parent", parent.replace(check, "    //@ lifetime_inclusion_trans(k, 'a, ka);\n" + check),
           "No matching heap chunks: [_]lifetime_dead_token(lft_of('a_typeid))")

    # Ask rustc separately about the same parent bound with and without A
    # in the receiver. Neither witness is input to the positive proof.
    witness = source.replace("    p\n", "    fn needs_bound<'b, B: 'b>() {}\n    needs_bound::<'a, A>();\n    p\n")
    rustc = ["rustc", "+nightly-2026-09-25", "--edition", "2024", "-Awarnings",
             "--error-format=short", "--emit=metadata", "--crate-type=lib", str(path)]
    path.write_text(witness)
    log = c.run("Unrelated A", rustc, negative=True)
    c.require("error[E0309]" in log and "`A` may not live long enough" in log, log)
    path.write_text(witness.replace("&'a mut T", "&'a mut (T, A)"))
    c.run("A in the receiver", rustc)


def diagnose(tree, label, expected, context, *extra):
    vf = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
    log = c.run(label, [vf, "-skip_specless_fns", *c.ABORT, *extra, tree + "/lib.rs"],
                negative=True)
    message = next((x for x in log.splitlines() if ": error:" in x), "")
    c.require("Assertion might not hold." in message and expected in message and context in log,
              log[-4000:])
    print(message)


def insert_obligation(module, name, test):
    # Take only the required statement from the pinned Vec example.
    # Supply a fresh diagnostic body that stops at the missing fact.
    path = Path("transport") / module
    reference = (c.CONTEXT.parent / "verified" / module).read_text()
    start = reference.index("lem " + name + "_own_mono<")
    statement = reference[start:reference.index("\n{", start)]
    code = path.read_text()
    pos = code.index("@*/", code.index("lem " + name + "_send<"))
    body = ("\n{\n    open " + name + "_own::<T0, A0>(t, v);\n    " + name +
            "_inv();\n    assert " + test + ";\n}\n\n")
    path.write_text(code[:pos] + statement + body + code[pos:])
    return str(path) + ":" + str(code.count("\n", 0, pos) + 1)


with tempfile.TemporaryDirectory() as work:
    os.chdir(work)
    c.require(sys.argv[1:] in ([], ["--small"]), "Usage: bash repros/obligations.sh [--small]")
    check_regions()
    check_scoped()
    if sys.argv[1:]:
        os.chdir(c.HERE)
        sys.exit(0)
    c.prepare()
    path = Path("proof/vec/mod.rs")
    path.write_text(path.read_text().replace(c.BOUND, "assert lifetime_inclusion('a, lft_of_type::<A>()) == true;"))
    diagnose("proof", "Implied allocator bound", "lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))",
             f"Function '{c.VEC}{c.PUSH}': Function prototype implementation check")

    shutil.copytree("proof", "transport")
    raw = Path("verified/raw_vec/mod.rs").read_text()
    Path("transport/raw_vec/mod.rs").write_text(raw.replace(
        "let outcome = call();", "let returned = call(); let outcome = returning(returned);"))
    vec = insert_obligation("vec/mod.rs", "Vec", "upcast::<usize, usize>(v.len) == v.len")
    insert_obligation("raw_vec/mod.rs", "RawVec", "std::mem::size_of::<T0>() == std::mem::size_of::<T1>()")
    diagnose("transport", "Element size", "sizeof(T0_typeid) = sizeof(T1_typeid)",
             "Verifying function 'raw_vec::RawVec_own_mono'")
    # Isolate the next failure because RawVec stops the ordinary run first.
    diagnose("transport", "Length upcast", "upcast(get_vec::Vec_len(v)) = get_vec::Vec_len(v)",
             "Verifying function 'vec::Vec_own_mono'", "-focus", vec)
    os.chdir(c.HERE)
PY
