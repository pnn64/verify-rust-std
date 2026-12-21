"""Verify automatic field cleanup for a client of the two public methods."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import resource
import shutil
import tempfile
import time

import check as c
from indexed import change, section
from repros import backing, closed

HERE = Path(__file__).parent.resolve()
REPROS = c.HERE / "repros"
DROP = "pending::<pending::Pending<'r, T, A> as core::ops::Drop>::drop"
PLAIN = "unindexed"
TRIP = "indexed_client.rs"


def own_result(source):
    # Hand back the actual pair as one owned value before control reaches
    # the caller. The two exact result equalities remain in the contract.
    code = source
    for start, state in (("req", "?status, false"), ("ens", "status, true"), ("on_unwind_ens", "status, false")):
        old = "\n" + start + " thread_token(currentThread)"
        code = change(code, old, "\n" + start + " ghost_cell::<bool>(" + state + ") &*& thread_token(currentThread)")
    old = "    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&\n"
    owned = "    <returned::Returned<T, std::option::Option<T>>>.own(currentThread, result) &*&\n"
    code = change(code, old, owned)
    code = change(code, "    let outcome = call();", "    let status = create_ghost_cell(false);\n    let outcome = call();")
    code = change(code, section(code, "        returning(pair) => {", "\n        }"), "        returning(pair) => {}")
    step = "    assert *x |-> ?last;"
    code = change(code, step, "    ghost_cell_leak::<bool>(status);\n" + step)
    close = """            //@ close <std::option::Option<T>>.own(currentThread, Option::Some(replacement));
            //@ close <returned::Returned<T, std::option::Option<T>>>.own(currentThread, returned::Returned::<T, std::option::Option<T>> { original: value, popped: Option::Some(replacement) });
            //@ ghost_cell_mutate(status, true);
"""
    for result in ("Returned { original, popped: Some(replacement) }", "Returned { original, popped }"):
        code = change(code, "            " + result, close + "            " + result)
    c.require(c.indexed.GHOST.sub("", source).split() == c.indexed.GHOST.sub("", code).split(), "Changed round trip")
    return code


def without_index(code):
    return (code.replace("indexed_client::", "round_trip::").replace("indexed::", "vec::")
            .replace("'r, T, A", "T, A").replace("/*@::<T, A, 'r, 'r>@*/", "")
            .replace("/*@::<T, A, 'r>@*/", ""))


def install(tree, indexed):
    # Reuse the checked recovery proof with the actual client's unwind
    # condition. The unindexed proof frames its storage support separately.
    module = "indexed.rs" if indexed else "vec/mod.rs"
    name = "pending" if indexed else PLAIN
    path = Path(tree, TRIP if indexed else "round_trip.rs")
    source = path.read_text()
    unwind = section(source, "on_unwind_ens ", ";").removeprefix("on_unwind_ens ")
    path.write_text(own_result(source))

    cleanup = (REPROS / "cleanup.rs").read_text()
    lemmas = "/*@\n" + section(cleanup, "pred failed", "\n@*/")
    if not indexed:
        lemmas = without_index(lemmas).replace(c.indexed.INCLUSION + " &*& ", "")
        # vec precedes round_trip in the crate's lemma order.
        prefix = section(source, "lem take_prefix<T>", "\n}")
        lemmas = change(lemmas, "pred failed", prefix + "\n\npred failed")
        lemmas = change(lemmas, "round_trip::take_prefix(", "take_prefix(")
    lemmas = change(lemmas, "// ROUND_TRIP_UNWIND", unwind.replace("currentThread", "t"))
    with Path(tree, module).open("a") as out:
        out.write("\n" + lemmas + "\n")
        if indexed:
            out.write((REPROS / "assemble.rs").read_text())

    code = (HERE / "pending.rs").read_text()
    if not indexed:
        code = without_index(code.split("// Construction from initialized parts")[0])
    clause = re.sub(r"\bx\b", "(&(*self).vec)", unwind[:-1].replace("replacement", "args.popped"))
    Path(tree, name + ".rs").write_text(change(code, "// ROUND_TRIP_FAILURE", clause))
    with Path(tree, "lib.rs").open("a") as out:
        out.write("\nmod " + name + ";\n")


def stage():
    c.prepare()
    c.fixed_parameters("verified", "jobs", clients=False)
    root = Path("jobs")
    vec = root / closed.VEC
    vec.write_text(backing.target(vec.read_text()))
    lib = root / "lib.rs"
    lib.write_text(change(lib.read_text(), "mod reborrow;", ""))
    (root / "reborrow.rs").unlink()
    c.indexed.add_index("jobs", c.HERE, c.SELECTED["Vec"][1], c.BOUND)
    # Keep the scalar helper reference inside len so the same module
    # shell also compiles with the original six methods for refinement.
    path = root / "indexed.rs"
    code = change(path.read_text(), "use crate::vec::" + c.MAXIMUM + ";", "")
    path.write_text(change(code, c.MAXIMUM + "::<T>()", "crate::vec::" + c.MAXIMUM + "::<T>()"))
    for indexed in (True, False):
        install("jobs", indexed)
    for panic in ("abort", "unwind"):
        tree = "jobs_" + panic
        shutil.copytree(root, tree)
        if panic == "abort":
            c.abort_outcomes(tree, (closed.VEC, 4), ("raw_vec/mod.rs", 3), ("round_trip.rs", 1),
                             ("indexed.rs", 4), (TRIP, 1), ("pending.rs", 1), (PLAIN + ".rs", 1))
        else:
            c.import_constant(tree)
        c.audit_assumptions(tree)


def baseline(tree, before, modules):
    # Use the production methods verbatim in the indexed impl too.
    # Only the enclosing type and impl have the extra lifetime parameter.
    shutil.copytree(tree, before)
    for module in c.MODULES:
        shutil.copyfile(Path(modules, module), Path(before, module))
    source = Path(before, closed.VEC).read_text()
    methods = []
    for name in c.SELECTED["Vec"][1]:
        decl, = re.findall(r"^    pub (?:const )?fn " + name + r"\b.*?^    }$", source, re.M | re.S)
        methods.append(decl)
    path = Path(before, "indexed.rs")
    code = path.read_text()
    original = section(code, "    pub fn pop(", "\n}\n\n#[rustc_const_unstable")
    code = change(code, original, "\n\n".join(methods) + "\n}\n\n#[rustc_const_unstable")
    c.require(c.MAXIMUM not in code, "Unexpected helper in baseline")
    path.write_text(code)


def refine(panic):
    tree = "jobs_" + panic
    before = tree + "_original"
    baseline(tree, before, "fixed")
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    log = c.run("Refinement " + tree, [str(closed.BIN / "refinement-checker"), *c.REFINE[1:], args,
                                      before + "/lib.rs", tree + "/lib.rs"])
    c.require("No refinement errors found" in log, log[-3000:])
    indexed = (c.indexed.METHOD.replace("'r", "'_"), c.SELECTED["Vec"][1])
    for prefix, names in (*c.SELECTED.values(), indexed):
        for name in names:
            fn = prefix + name
            c.require("Checking function body " + fn + "\n" in log, "Missing refinement " + fn)
    c.require(log.count("Entering inlined call of vec::" + c.MAXIMUM) == 2, "Missing scalar refinement")
    print(tree, "refined both sets of Vec methods, the five RawVec accessors and both constant calls")


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    code = closed.rustc("jobs_" + panic, args)
    reference = closed.rustc("production", args)
    c.check_constant(code)
    c.indexed.compare_mir(code, c.SELECTED["Vec"][1])
    c.indexed.compare_mir(reference, c.SELECTED["Vec"][1])

    def mir(source, name):
        return section(source, "fn " + name, "\n}")

    for fn in ("drop", "package", "owned", "drop_job"):
        def get(source, module):
            name = module + "::" + ("<impl at " + module + ".rs:" if fn == "drop" else fn + "(")
            body = mir(source, name)
            return re.sub(r"<impl at [^>\n]+>", "<impl>", body)

        plain = get(code, PLAIN)
        c.require(plain == get(reference, PLAIN), "Production caller changed for " + fn)
        indexed = get(code, "pending")
        normalized = (indexed.replace("pending::", "unindexed::").replace("indexed_client::", "round_trip::")
                      .replace("indexed::Vec<'_, ", "vec::Vec<").replace("Pending<'_, ", "Pending<")
                      .replace("Pending::<'_, ", "Pending::<"))
        c.require(plain == normalized, "Indexed caller changed for " + fn)
        if fn == "drop":
            for call in ("::take(", "round_trip::round_trip::<T, A>(", "core::mem::drop::<Returned<T, Option<T>>>("):
                c.require(plain.count(call) == 1, "Review Drop call " + call)
        if fn == "drop_job":
            c.require(plain.count("core::mem::drop::<P>(") == 1, "Missing explicit destruction of job")
        if fn == "owned":
            c.require("drop_job::<unindexed::Pending<T, A>>" in plain, "Wrong type for explicit destruction")
    c.require(mir(code, "round_trip::round_trip(") == mir(reference, "round_trip::round_trip("),
              "Production round trip changed")
    launch = mir(code, "launch(")
    c.require("assemble::" in launch and "pending::owned::" in launch, "Review assembly path")
    if panic == "unwind":
        drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", launch)
        c.require(len(drops) == 2 and all("debug " + name + " => " + local + ";" in launch
                  for name, local in zip(("replacement", "value"), drops)), "Review assembly drops")
    print("Both versions match the production caller MIR and retain the expected drops in", panic)


def verify(panic):
    tree = "jobs_" + panic
    abort = panic == "abort"
    flags = c.ABORT if abort else c.UNWIND
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run("Proof " + tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2500:])

    def check(name, normal, unwind, safe=True):
        c.check_body(log, name, safe=safe)
        body = log.partition("Verifying function '" + name + "'")[2].split("Verifying function '", 1)[0]
        c.require(body.count("Executing return statement") == (normal if abort else unwind), "Review " + name)

    if abort:
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in (*c.SELECTED.values(), (c.indexed.METHOD, c.SELECTED["Vec"][1])):
        for name in names:
            c.check_body(log, prefix + name, safe=True)
    for name in ("indexed_client::round_trip", "round_trip::round_trip"):
        c.check_body(log, name, safe=True)
    for name in ("vec::recover", "indexed::recover", "indexed::assemble", "vec::activate_slot", "vec::lend_slot"):
        c.check_body(log, name, safe=False)
    for module in ("pending", PLAIN):
        check(DROP if module == "pending" else DROP.replace("pending::", PLAIN + "::").replace("'r, ", ""), 2, 5)
        check(module + "::drop_job", 1, 2)
        check(module + "::package", 1, 1)
        check(module + "::owned", 1, 2)
    check("pending::launch", 1, 6, False)
    check("pending::construct", 1, 2, False)
    print(tree, "verified targets, safe clients, Drop implementations, constructor and cleanup paths")
    print(tree, log.strip().splitlines()[-1])


def controls():
    path = "pending.rs"
    plain = PLAIN + ".rs"
    plain_drop = DROP.replace("pending::", PLAIN + "::").replace("'r, ", "")
    missing = "No matching heap chunks: "

    # A generic destructor may unwind. Require the runner to reject a
    # claim that the call always returns for either receiver type.
    for mod in ("pending", PLAIN):
        old = "//@ on_unwind_ens thread_token(currentThread);\n{\n    core::mem::drop(job)"
        yield ("drop_unwind_" + mod, mod + ".rs", old, old.replace("thread_token(currentThread)", "false"),
               mod + "::drop_job", "Cannot prove false", "on_unwind_ens false;", False)

    # Negative checks in the compiler-generated Drop obligations.
    yield ("no_recover", path, "indexed::recover::<'r, T, A>(t, x);", "", DROP,
           missing + "points_to<indexed::Vec<'r, T, A>>", "assert *x |-> ?last;", True)
    yield ("wrong_drop", plain, "vec::recover::<T, A>(t, x);", "", plain_drop,
           missing + "points_to<vec::Vec<T, A>>", "assert *x |-> ?last;", True)
    yield ("wrong_exit", path, "if !ok {", "if ok {", DROP,
           missing + "[_]indexed::struct_Vec_padding", "[?h]indexed::struct_Vec_padding(?header)", True)
    yield ("no_outer_owner", path, "close <indexed::Vec<'r, T, A>>.own(t, last);", "", DROP,
           missing + "indexed::Vec_own", "pub vec: Vec<'r, T, A>", True)
    yield ("keep_vec", path, "assert last.len == n && last.buf == start.vec.buf;", "assert last.len == n + 1;", DROP,
           "Assertion might not hold. (Cannot prove get_indexed::Vec_len(", "assert last.len == n + 1;", True)
    yield ("no_token", plain, "let status = create_ghost_cell(false);", "let status = create_ghost_cell(true);",
           plain_drop, "Cannot prove unboxed_bool(boxed_bool(true)) == false", "req ghost_cell::<bool>(?status, false)", True)

    # The pair and spare storage must agree with the actual operation.
    yield ("swapped", path, "Some(Returned { original: value, popped: replacement })",
           "Some(Returned { original: replacement, popped: value })", "pending::package",
           missing + "pending::Inputs_own", "pub pair: Inputs<Option<Returned<T, T>>>", False)
    yield ("unfinished", path, "ghost_cell::<bool>(status, input != Option::None)", "ghost_cell::<bool>(status, false)",
           DROP, "Cannot prove true == false", "ghost_cell::<bool>(status, false)", False)
    yield ("swap", path, "args.original, args.popped,", "args.popped, args.original,", DROP,
           "Cannot prove prefix = append(xs, cons(get_returned::Returned_popped(args)", "prefix == append(xs, [args.popped])", False)
    yield ("full_jump", path,
           "rest == if n == cap { spare } else { cons(some(args.popped), tail(spare)) }\n        } else {",
           "rest == spare\n        } else {", DROP, "tail(spare))) = spare", "rest == spare", False)
    for label, file, result in (("bad_answer", "round_trip.rs", "original, popped: Some(replacement)"),
                                ("stale_ghost", TRIP, "original, popped")):
        tail = "\n            Returned { " + result + " }"
        yield (label, file, "//@ ghost_cell_mutate(status, true);" + tail, "//@ assert true;" + tail,
               Path(file).stem + "::round_trip", "Cannot prove false == true", "ens ghost_cell::<bool>(status, true)", False)
    yield ("wrong_pop", "indexed.rs", "retire_last(t, id.lft, p, len, cap);", "", "indexed::recover",
           missing + "array_at_lft<T>(", "array_at_lft(id.lft, p, n, xs)", False)

    # The input is consumed even if assembly or later destruction unwinds.
    yield ("launch_static", path, "launch/*@::<'r, T, A>@*/", "launch/*@::<'static, T, A>@*/", "pending::construct",
           "Cannot prove lifetime_inclusion(lft_of('static_typeid), lft_of_type(A_typeid))",
           "lifetime_inclusion('r, lft_of_type::<A>())", False)
    unwind = "//@ on_unwind_ens thread_token(currentThread) &*& *input |-> Option::"
    yield ("early_job", path, unwind + "None;", unwind + "Some(v);", "pending::construct",
           "Cannot prove that 'std::option::Option::None'", "*input |-> Option::Some(v);", False)
    for label, field, suffix, new in (("no_value", "value", " &*&", ""), ("no_inputs", "replacement", ";", "true;")):
        yield (label, path, f"<T>.own(currentThread, args.{field})" + suffix, new, "pending::launch",
               missing + f"own(T_typeid)(currentThread, get_pending::Parts_{field}(args))",
               "*to_drop |-> ?v &*& <T>.own(t, v)", False)


def reject(case):
    label, file, old, new, fn, diagnostic, location, prototype = case
    c.mutate_ghost("jobs_unwind", label, file, (old, new))
    c.audit_assumptions(label)
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"]
    log = c.run(label, cmd, negative=True)
    lines = log.splitlines()
    pos = next((i for i, line in enumerate(lines) if ": error:" in line), -1)
    context = ("Function '" + fn + "': Function prototype implementation check" if prototype
               else "Verifying function '" + fn + "'")
    c.require(0 <= pos < len(lines) - 1 and diagnostic in lines[pos] and location in lines[pos + 1]
              and ": note: " + context in log, log[:3200])
    print("Rejected", label, "in", fn)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    baseline("jobs", "production", "original")
    print("Both Drop clients run without -allow_assume. The unindexed proof uses conditional backing.")
    mutants = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, ("abort", "unwind")))
        verify("abort")  # Check the scalar helper before importing its contract.
        verify("unwind")
        list(pool.map(refine, ("abort", "unwind")))
        list(pool.map(reject, mutants))
    print(f"Drop checks passed. 2 proofs, 2 refinements and {len(mutants)} expected failures.")


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-pending-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
