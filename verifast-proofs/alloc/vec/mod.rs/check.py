"""Run the Phase 1 Vec checks without editing the checkout or the distribution."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

from functional import functional_client, project
from guarded import add_guard, nonzero_bound
import direct
import indexed
import inlined
import regions

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parents[3] / "library/alloc/src"
CONTEXT = Path(os.environ["VERIFAST_HOME"]) / "tests/rust/safe_abstraction/vec/original"
ARGS = "--edition 2024 -Awarnings -C panic=abort"
UNWIND_ARGS = ARGS.replace("panic=abort", "panic=unwind")
COMMON = ["verifast", "-skip_specless_fns"]
ABORT = ["-ignore_unwind_paths", "-rustc_args", ARGS]
UNWIND = ["-extern_spec", "vec=maximum.rsspec", "-rustc_args", UNWIND_ARGS]
VF = [*COMMON, "-allow_assume", *ABORT]
VF_UNWIND = [*COMMON, "-allow_assume", *UNWIND]
MAXIMUM = "max_slice_len__VeriFast_wrapper"
REFINE = ["refinement-checker", "--verbose", "1", "--rustc-args"]
POP, PUSH = "pop", "push_within_capacity"
VEC = "vec::Vec::<T, A>::"
SELECTED = {
    "Vec": (VEC, (POP, PUSH, "as_ptr", "as_mut_ptr", "capacity", "len")),
    "RawVec": ("raw_vec::RawVec::<T, A>::", ("ptr", "capacity")),
    "RawVecInner": ("raw_vec::RawVecInner::<A>::", ("ptr", "non_null", "capacity")),
}
MODULES = ("vec/mod.rs", "raw_vec/mod.rs")
BOUND = "assume(lifetime_inclusion('a, lft_of_type::<A>()));"
# Further targets, adapted from the proofs in the release's Vec example. Only
# the abort-mode fixed-parameter proof checks them for now. prepare() removes
# their annotations from the staged sources of every other configuration.
# Each entry is (type, method, whether the method is safe). Vec<T> is the
# impl for the global allocator and raw_vec names a free function.
PORTED = (
    ("Vec<T>", "from_raw_parts", False),
    ("Vec<T>", "from_parts", False),
    ("Vec", "from_raw_parts_in", False),
    ("Vec", "from_parts_in", False),
    ("Vec", "set_len", False),
    ("Vec", "truncate", True),
    ("Vec", "swap_remove", True),
    ("Vec", "try_remove", True),
    ("Vec", "remove", True),
    ("Vec", "push_mut", True),
    ("Vec", "push", True),
    ("Vec", "insert_mut", True),
    ("Vec", "insert", True),
    ("RawVec", "from_raw_parts_in", False),
    ("RawVec", "from_nonnull_in", False),
    ("RawVecInner", "from_raw_parts_in", False),
    ("RawVecInner", "from_nonnull_in", False),
    ("raw_vec", "new_cap", False),
    ("raw_vec", "min_non_zero_cap", True),
    ("raw_vec", "layout_array", True),
    ("RawVecInner", "current_memory", False),
    ("RawVecInner", "set_ptr_and_cap", False),
    ("RawVecInner", "finish_grow", False),
    ("RawVecInner", "grow_amortized", False),
    ("RawVecInner", "grow_one", False),
    ("RawVec", "grow_one", True),
)
PREFIX = {ty: prefix for ty, (prefix, _) in SELECTED.items()} | {"Vec<T>": "vec::Vec::<T>::", "raw_vec": "raw_vec::"}
GHOST = re.compile(r"//@[^\n]*|/\*@.*?@\*/", re.S)
# The ported Global constructors need this trusted fact about the crate's
# own Global allocator. It mirrors the pinned std specification.
AXIOM = "/*@\n// Global allocator axiom."
# Nested panic helpers. Under -skip_specless_fns VeriFast 26.10 drops every
# function without a contract, and it reads any annotation inside a function
# body as a ghost command. A nested `fn assert_failed(..) -> !` can therefore be
# neither specified nor called. Each method listed here cuts its out-of-bounds
# path right before that call. The helper is safe code that returns `!`, and
# with panic=abort the panic cannot unwind into the caller.
NESTED_PANIC = ("swap_remove", "remove", "insert_mut")
PANIC_CUT = "assume(false); // Nested panic helper, see NESTED_PANIC in check.py."


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(label, command, *, cwd=".", negative=False):
    start = time.monotonic()
    proc = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    sys.stdout.write(f"{label}  {time.monotonic() - start:.1f}s  exit {proc.returncode}\n")
    if not (proc.returncode > 0 if negative else proc.returncode == 0):
        raise SystemExit(f"{label} unexpected result\n{proc.stdout[-6000:]}")
    return proc.stdout


def prepare():
    for path in MODULES:
        require((HERE / "original" / path).read_bytes() == (LIBRARY / path).read_bytes(),
                f"Stale {path}. Run the Vec update.sh and review the merge.")
        print(f"Identical to library/alloc/src/{path}")
    # Use the release's *unannotated* alloc crate for out-of-scope modules.
    shutil.copytree(CONTEXT, "original")
    root = Path("original/lib.rs")
    root.write_text("#![feature(register_tool)]\n#![register_tool(lint)]\n" + root.read_text())
    for name in ("alloc", "boxed", "rc", "sync"):
        path = Path(f"original/{name}.rs")
        path.write_text(path.read_text().replace(
            'feature = "allocator_api", since = "CURRENT_RUSTC_VERSION"',
            'feature = "allocator_api", since = "1.100.0"'))
    Path("original/vec/spec_extend_with.rs").write_text((LIBRARY / "vec/spec_extend_with.rs").read_text())
    shutil.copytree("original", "verified")
    for tree in ("original", "verified"):
        for path in MODULES:
            # Normalize line endings for the Linux tools only after the byte comparison.
            (Path(tree) / path).write_text((HERE / tree / path).read_text())

    # Keep both production definitions for refinement. Only the separate
    # type-interpretation harness fixes the parameters of the exclusive loan.
    fixed_parameters("original", "fixed")
    fixed_parameters("verified", "proof")
    # Later configurations start from the verified tree. Without annotations
    # -skip_specless_fns skips the ported methods there.
    strip_ported("verified")
    audit_assumptions("proof", allow_bound=True, ported=True)
    project("original", "body_original", SELECTED)
    project("verified", "body_proof", SELECTED)
    for tree in ("body_original", "body_proof"):
        add_client_result(tree)
        add_round_trip(tree, copies=True)
        with (Path(tree) / "lib.rs").open("a") as out:
            out.write("\nmod loans;\n")
        loans = (HERE / "loans.rs").read_text() + "\n" + (HERE / "loan_clients.rs").read_text()
        (Path(tree) / "loans.rs").write_text(loans)
    audit_assumptions("body_proof")
    abort_outcomes("proof", ("vec/mod.rs", 4), ("raw_vec/mod.rs", 3), ("reborrow.rs", 1),
                   ("round_trip.rs", 1))
    abort_outcomes("body_proof", ("loans.rs", 3))


def ported_methods(code, name):
    # Methods at impl indentation and free functions, from the signature to the
    # closing brace. A safety_proof block also closes there, followed by @*/.
    head = r"^(    |)(?:pub(?:\([a-z]+\))? )?(?:const )?(?:unsafe )?fn " + re.escape(name) + r"\b"
    return list(re.finditer(head + r".*?^\1}$(?!\n\1@)", code, re.M | re.S))


def blank(match):
    # Keep every line in place. Rustc names impls by their source location.
    return "\n" * match[0].count("\n")


def strip_ported(tree):
    selected = {name for _, names in SELECTED.values() for name in names}
    for path in MODULES:
        file = Path(tree) / path
        code = file.read_text()
        names = {name for ty, name, _ in PORTED if ty.startswith("Vec") == (path == "vec/mod.rs")}
        for name in sorted(names):
            require(name not in selected, "A ported method is already selected: " + name)
            found = ported_methods(code, name)
            require(any(GHOST.search(m[0]) for m in found), f"Missing annotations of ported {name}")
            for m in reversed(found):
                code = code[:m.start()] + GHOST.sub(blank, m[0]) + code[m.end():]
        if path == "vec/mod.rs":
            start = code.index(AXIOM)
            end = code.index("@*/\n", start) + 4
            code = code[:start] + "\n" * code.count("\n", start, end) + code[end:]
        file.write_text(code)


def add_client_result(tree):
    (Path(tree) / "returned.rs").write_text((HERE / "returned.rs").read_text())
    with (Path(tree) / "lib.rs").open("a") as out:
        out.write("\nmod returned;\n")


def add_round_trip(tree, *, copies=False):
    code = (HERE / "round_trip.rs").read_text()
    (Path(tree) / "round_trip.rs").write_text(functional_client(code) if copies else code)
    with (Path(tree) / "lib.rs").open("a") as out:
        out.write("\nmod round_trip;\n")


def abort_outcomes(tree, *modules):
    # Abort mode gives safety_proof a bare return value. Reconstruct the
    # successful outcome for the common ghost proof, on the same source line.
    for module, count in modules:
        path = Path(tree) / module
        code = path.read_text()
        call = "let outcome = call();"
        require(code.count(call) == count, "Review outcome adapters in " + module)
        path.write_text(code.replace(call, "let returned = call(); let outcome = returning(returned);"))


def fixed_parameters(source, destination, *, clients=True):
    shutil.copytree(source, destination)
    raw = Path(destination) / "raw_vec/mod.rs"
    text = raw.read_text()
    require(text.count("_marker: PhantomData<T>,") == 1, "RawVec marker changed")
    text = text.replace("_marker: PhantomData<T>,",
                        "_marker: PhantomData<T>, _fixed: PhantomData<fn(T, A)>,")
    text = re.sub(r"_marker: PhantomData(?=[, ])", "_marker: PhantomData, _fixed: PhantomData", text)
    raw.write_text(text)
    add_client_result(destination)
    add_round_trip(destination)
    (Path(destination) / "reborrow.rs").write_text((HERE / "reborrow.rs").read_text())
    with (Path(destination) / "lib.rs").open("a") as out:
        out.write("\nmod reborrow;\n")
    if not clients:
        return
    (Path(destination) / "clients.rs").write_text((HERE / "clients.rs").read_text())
    with (Path(destination) / "lib.rs").open("a") as out:
        out.write("\nmod clients;\n")


def audit_assumptions(tree, *, allow_bound=False, ported=False):
    assumptions = []
    for path in Path(tree).rglob("*.rs"):
        for ghost in re.findall(r"//@(.*?$)|/\*@(.*?)@\*/", path.read_text(), re.M | re.S):
            for line in "".join(ghost).splitlines():
                if re.search(r"\bassume(?:_correct)?\b", line):
                    assumptions.append((str(path), line.strip()))
    expected = [(f"{tree}/vec/mod.rs", BOUND)] if allow_bound else []
    if ported:
        # Only the trusted Global allocator lemma, in its delimited block.
        code = (Path(tree) / "vec/mod.rs").read_text()
        block = code[code.index(AXIOM):code.index("@*/", code.index(AXIOM))]
        require(block.count("assume(false);") == 1 and block.count("\nlem ") == 1, "Review the Global axiom")
        expected.insert(0, (f"{tree}/vec/mod.rs", "assume(false);"))
        site = r"\n( +)//@ " + re.escape(PANIC_CUT) + r"\n\1assert_failed\(index, (?:len\);|self\.len\(\)\)) //~allow_dead_code\n"
        for name in NESTED_PANIC:
            body, = (m[0] for m in ported_methods(code, name))
            require(len(re.findall(site, body)) == 1, "Review the nested panic cut in " + name)
        require(code.count(PANIC_CUT) == len(NESTED_PANIC), "Review the nested panic cuts")
        expected += [(f"{tree}/vec/mod.rs", PANIC_CUT)] * len(NESTED_PANIC)
    require(sorted(assumptions) == sorted(expected), f"Review assumptions: {assumptions}")
    if allow_bound:
        code = (Path(tree) / "vec/mod.rs").read_text()
        expected_site = nonzero_bound(BOUND) + "\n                    lend_slot('a, _t, self, aid, base, len);"
        require(code.count(expected_site) == 1, "Review the scope of the allocator premise")
        print("Rust implied bound used by push safety_proof for non-ZSTs without static backing:", BOUND)


def check_constant(code):
    # No calls or unwind edges in either the runtime or the const-eval MIR.
    expected = """fn max_slice_len__VeriFast_wrapper() -> usize {
    let mut _0: usize;

    bb0: {
        _0 = const <T as core::mem::SizedTypeProperties>::MAX_SLICE_LEN;
        return;
    }
}"""
    bodies = re.findall(r"^fn " + MAXIMUM + r"\(.*?^}", code, re.S | re.M)
    require(bodies == [expected, expected], "Review the slice limit helper MIR")


def check_drop_edges(fn, body, *, unwind):
    # VeriFast 26.10's MIR Drop translation follows the normal successor.
    # Require zero implicit drops except for push's still-owned argument
    # during cleanup, where a second panic terminates the process.
    drops = re.findall(r"^\s*drop\(.*$", body, re.M)
    if unwind and fn == PUSH:
        pattern = r"\(cleanup\): \{\s*drop\((_\d+)\) -> \[return: bb\d+, unwind terminate\(cleanup\)\];"
        local = re.findall(pattern, body)
        require(len(drops) == len(local) == 1 and f"debug value => {local[0]};" in body,
                "Review push cleanup in " + body.splitlines()[0])
    else:
        require(not drops, "Review implicit drop in " + body.splitlines()[0])


def mir(tree, args=ARGS, *, copies=False, borrow=False):
    # Compare every selected method, including const-eval MIR where present.
    folder, flags = regions.flags(tree, args) if borrow else (None, [])
    code = run("rustc " + tree, ["rustc", "+nightly-2026-09-25", *args.split(),
               *flags, "-Zunpretty=mir", "--crate-type=lib", "lib.rs"], cwd=tree)
    if tree not in ("original", "body_original"):
        check_constant(code)
    methods = {(ty, fn): [] for ty, (_, names) in SELECTED.items() for fn in names}
    private = {key: [] for key in methods}
    for block in re.findall(r"^fn (?:raw_vec|vec)::<impl at .*?^}", code, re.S | re.M):
        header = block.splitlines()[0]
        match = re.search(r"::(vf_)?(\w+)\(_1: &(?:mut )?(\w+)<", header)
        if match:
            key = (match[3], match[2])
            if key in methods:
                if match[1]:
                    private[key].append(block.replace("::vf_", "::"))
                else:
                    methods[key].append(block)
    for (ty, fn), blocks in methods.items():
        expected = 1 if fn in (POP, PUSH) else 2
        require(len(blocks) == expected, f"Unexpected MIR count for {ty}::{fn} in {tree}")
        for block in blocks:
            check_drop_edges(fn, block, unwind=args == UNWIND_ARGS)
        if copies:
            require(private[ty, fn] == blocks, f"Body copy changed MIR of {ty}::{fn} in {tree}")
    if copies:
        caller = re.findall(r"^fn round_trip\(.*?^}", code, re.S | re.M)
        copy = re.findall(r"^fn vf_round_trip\(.*?^}", code, re.S | re.M)
        require(len(caller) == len(copy) == 1, "Missing round trip MIR in " + tree)
        normalized = copy[0].replace("fn vf_round_trip(", "fn round_trip(")
        for name in (POP, PUSH):
            normalized = normalized.replace("::vf_" + name + "(", "::" + name + "(")
        require(normalized == caller[0], "Round trip copy changed MIR in " + tree)
    return (methods, regions.read(folder)) if borrow else methods


def check_body(log, fn, *, safe):
    if safe:
        require(f"Function '{fn}': Function prototype implementation check" in log,
                f"Missing safe-abstraction check for {fn}")
    body = log.partition(f"Verifying function '{fn}'")[2].split("Verifying function '", 1)[0]
    require("Executing return statement" in body, f"Missing body execution for {fn}")


def verify(tree, flags, *, functional=False):
    log = run(f"VeriFast {tree}", [*flags, "-verbose", "1", f"{tree}/lib.rs"])
    require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if "-extern_spec" not in flags:
        check_body(log, "vec::" + MAXIMUM, safe=True)
        print("Checked the slice limit helper")
    for prefix, names in SELECTED.values():
        for name in names:
            fn = prefix + ("vf_" if functional else "") + name
            check_body(log, fn, safe=not functional)
            if name in (POP, PUSH, "len"):
                print("Checked covariant body" if functional else "Checked body and safety_proof", fn)
    client = "round_trip::vf_round_trip" if functional else "round_trip::round_trip"
    check_body(log, client, safe=not functional)
    for lemma in ("vec::retire_last", "round_trip::take_prefix"):
        require(f"Verifying function '{lemma}'" in log, "Missing proof of " + lemma)
    for lemma in ("static_outlives", "move_zst_cell", "lend_zst"):
        check_body(log, "vec::" + lemma, safe=False)
    if tree in ("proof", "unwind"):
        regions.check_trace(tree, log, BOUND)
    if tree == "body_unwind":
        check_body(log, "vec::inlined_limits", safe=False)
        inlined.check_calls(tree, log)
    print("Checked static storage and both directions of the ZST loan in", tree)
    print("Checked exact round trip and slot recovery in", tree)
    if functional:
        for region, name in (("a", "push"), ("a", "pop"), ("b", "push_borrowed")):
            fn = f"loans::Loan::<'{region}, T, A>::{name}"
            check_body(log, fn, safe=True)
            print("Checked exclusive loan body and safety_proof", fn)
        check_body(log, "loans::allocator_contents", safe=False)
        for event in ("Function 'loans::Loan_send': Function prototype implementation check",
                      "Verifying function 'loans::Loan_send'", "Verifying function 'loans::send_contents'",
                      "Function 'loans::Loan_own_mono': Function prototype implementation check",
                      "Verifying function 'loans::Loan_own_mono'", "Verifying function 'loans::finish'",
                      "Verifying function 'loans::open_view'", "Verifying function 'loans::close_view'"):
            require(event in log, "Missing loan check: " + event)
        print("Checked Send, lifetime shortening and closure of the exclusive loan")
        if tree == "body_proof":
            for name in ("from_borrow", "use_loan", "storage_loan", "replace_then_pop", "token_then_pop",
                         "reuse_view", "lend_and_reuse", "reuse"):
                check_body(log, "loans::" + name, safe=name == "reuse_view")
                print("Checked loan client", name)
    else:
        check_body(log, "reborrow::safe_reborrow", safe=True)
        for lemma in ("vec::finish_receiver", "vec::lend_slot", "reborrow::end_child",
                      "reborrow::lend_allocator", "reborrow::recover_allocator"):
            require(f"Verifying function '{lemma}'" in log, "Missing proof of " + lemma)
        print("Checked the shared slot conversion and caller's allocator loan in", tree)
        print("Checked the direct safe client and its prototype in", tree)
    if tree.startswith("guarded"):
        for name in ("use_values", "use_reference", "Loan_send", "Loan_own_mono"):
            check_body(log, "slot::" + name, safe=True)
        check_body(log, "slot::from_borrow", safe=False)
        for lemma in ("vec::split_receiver", "vec::defer_slot", "slot::finish", "slot::end_child", "slot::send_contents"):
            require(f"Verifying function '{lemma}'" in log, "Missing proof of " + lemma)
        print("Checked public push and pop from ordinary storage with reference and value contracts in", tree)
        for name in SELECTED["Vec"][1]:
            check_body(log, indexed.METHOD + name, safe=True)
        check_body(log, "indexed_client::round_trip", safe=True)
        check_body(log, "indexed::witness", safe=False)
        for lemma in ("give_index", "remove_index", "lend_slot", "finish_receiver", "static_outlives", "move_zst_cell", "lend_zst"):
            require(f"Verifying function 'indexed::{lemma}'" in log, "Missing indexed proof of " + lemma)
        for lemma in ("Vec_send", "Vec_share_full", "Vec_share_mono", "init_ref_Vec"):
            require(f"Function 'indexed::{lemma}': Function prototype implementation check" in log
                    and f"Verifying function 'indexed::{lemma}'" in log, "Missing indexed rule " + lemma)
        print("Checked indexed Vec prototypes, bodies, round trip and ownership witness in", tree)
    if tree.startswith("guarded") or tree == "body_proof":
        require("Verifying function 'vec::split_allocator_loan'" in log,
                "Missing allocator lifetime proof")
        print("Checked the allocator token split in", tree)
    if tree == "proof":
        for client in ("pop_client", "empty_storage"):
            check_body(log, "clients::" + client, safe=False)
            print("Checked client", client)
        for ty, name, safe in PORTED:
            check_body(log, PREFIX[ty] + name, safe=safe)
        print("Checked ported bodies with panic=abort:", ", ".join(name for _, name, _ in PORTED))
    else:
        for ty, name, _ in PORTED:
            require(f"Verifying function '{PREFIX[ty]}{name}'" not in log, f"Unexpected check of {name} in {tree}")
    print(log.strip().splitlines()[-1])


def import_constant(tree):
    # Reuse the proved scalar contract verbatim. The pinned translator produces
    # a fn_outcome instead of a usize for this associated constant on unwind.
    path = Path(tree) / "vec/mod.rs"
    text = path.read_text()
    signature = f"fn {MAXIMUM}<T>() -> usize"
    start = text.index("const " + signature) + len("const " + signature)
    end = text.index("\n{", start)
    contract = text[start:end]
    require(contract.startswith("\n//@ req true;\n//@ ens result == ") and
            contract.endswith("\n//@ on_unwind_ens false;") and contract.count("\n") == 3,
            "Review the slice limit contract")
    spec = signature + ";" + contract + "\n"
    header = Path("maximum.rsspec")
    if header.exists():
        require(header.read_text() == spec, "Inconsistent slice limit contracts")
    else:
        header.write_text(spec)
    path.write_text(text[:start] + "\n" * contract.count("\n") + text[end:])


def inferred_bounds(tree):
    # Ask the compiler for well-formedness of the actual receiver type.
    # This diagnostic attribute intentionally exits with an error. Accept
    # only the expected notes on the right declarations, in an isolated copy.
    root = Path("bounds")
    shutil.copytree(tree, root)
    declarations = {
        "Receiver": ("&'a mut Vec<T, A>", ["A: 'a", "T: 'a"]),
        "Separate": ("&'a mut Vec<T>, A", ["T: 'a"]),
        "Nested": ("&'a mut Vec<T, &'r A>", ["'r: 'a", "A: 'a", "A: 'r", "T: 'a"]),
    }
    text = "use crate::{alloc::Allocator, vec::Vec};\n"
    expected = {}
    for name, (decl, claims) in declarations.items():
        params = "'a, 'r" if name == "Nested" else "'a"
        line = f"struct {name}<{params}, T, A: Allocator>({decl});"
        expected[line] = claims
        text += "#[rustc_dump_inferred_outlives]\n" + line + "\n"
    (root / "bounds.rs").write_text(text)
    with (root / "lib.rs").open("a") as out:
        out.write("\nmod bounds;\n")
    log = run("Rustc inferred receiver bounds",
              ["rustc", "+nightly-2026-09-25", *UNWIND_ARGS.split(), "--error-format=json",
               "--emit=metadata", "--crate-type=lib", "lib.rs"], cwd=root, negative=True)
    found = {}
    for line in log.splitlines():
        diagnostic = json.loads(line)
        if diagnostic["message"] == f"aborting due to {len(expected)} previous errors":
            continue
        require(diagnostic["message"] == "rustc_dump_inferred_outlives" and diagnostic["level"] == "error",
                diagnostic["message"])
        span, = diagnostic["spans"]
        require(span["is_primary"] and span["file_name"] == "bounds.rs", str(span))
        item, = span["text"]
        key = item["text"]
        require(key in expected and key not in found, key)
        found[key] = sorted(note["message"] for note in diagnostic["children"] if note["level"] == "note")
    require(found == expected, "Review Rust receiver bounds " + str(found))
    print("Rustc inferred A: 'a and T: 'a for the receiver and distinguished a separate allocator")


def check_borrow(tree, args, workers):
    # Check Rust's side of the lifetime premise before verifying either
    # ordinary prototype. Keep all witnesses out of the VeriFast inputs.
    path = Path("witness/vec/mod.rs")
    item = regions.ITEM
    if tree == "proof":
        shutil.copytree("verified", "witness")
        code = path.read_text()
        start = code.index("    pub fn push_within_capacity<'a>")
        opening = code.index("    @*/\n    {", start) + len("    @*/\n    {")
        path.write_text(code[:opening] + item + code[opening:])
        Path("witness/borrow_client.rs").write_text((HERE / "repros/borrow.rs").read_text())
        with Path("witness/lib.rs").open("a") as out:
            out.write("\nmod borrow_client;\n")
        for label, other in (("shorter", "'_, A"), ("element", "'a, T")):
            shutil.copytree("witness", label)
            Path(label, "vec/mod.rs").write_text(indexed.change(path.read_text(), item, item.replace("'a, A", other)))

    names = ("original", "verified", tree, "witness", "shorter", "element")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = {name: pool.submit(mir, name, args, borrow=True) for name in names}
        runs = {name: job.result() for name, job in jobs.items()}
    covariant, dump = runs["verified"]
    regions.check(dump)
    for name in ("original", tree):
        require(runs[name][1] == dump, "Changed push borrow checking in " + name)
    for name in (tree, "witness", "shorter", "element"):
        require(runs[name][0] == covariant, "Changed selected MIR in " + name)
    regions.check(runs["witness"][1], witness=True)
    regions.reject(runs["shorter"][1], "Witness for a shorter region")
    regions.reject(runs["element"][1], "Witness for another type")
    print("Selected MIR agrees with and without the invariant marker (" + args.split("=")[-1] + ")")
    print("Checked receiver, returned slot and allocator witness regions in", tree)
    if tree == "proof":
        return
    print("Rustc checked A: 'a in covariant push and a safe replace-then-pop client")
    client = (HERE / "repros/borrow.rs").read_text()

    # Negative controls for the same unmarked context. Each needs its own
    # type-checker diagnostic, independent of the VeriFast mutation tests.
    path.write_text(path.read_text().replace(item, item.replace("::<'a, A>", "::<'static, A>")))
    bad_client = client.replace("let original =", "let _overlap = v.pop(); let original =")
    Path("witness/borrow_client.rs").write_text(bad_client)
    log = run("Rustc negative borrow controls",
              ["rustc", "+nightly-2026-09-25", *UNWIND_ARGS.split(), "--error-format=short",
               "--emit=metadata", "--crate-type=lib", "lib.rs"], cwd="witness", negative=True)
    require(re.search(r"vec/mod\.rs:.*error\[E0310\].*`A` may not live long enough", log)
            and re.search(r"borrow_client\.rs:.*error\[E0499\].*cannot borrow .* as mutable", log),
            log[-2000:])
    print("Rejected A: 'static and a second mutable borrow while the slot is live")


def indexed_mir(tree, args):
    code = run("rustc " + tree, ["rustc", "+nightly-2026-09-25", *args.split(),
               "-Zunpretty=mir", "--crate-type=lib", "lib.rs"], cwd=tree)
    check_constant(code)
    direct.compare_mir(code, unwind=args == UNWIND_ARGS)
    print("Both direct callers have identical MIR in", tree)
    indexed.compare_mir(code, SELECTED["Vec"][1])
    for name in (POP, PUSH):
        pattern = rf"^fn indexed::<impl at [^>\n]+>::{name}\(_1: &mut indexed::Vec<.*?^}}"
        block, = re.findall(pattern, code, re.M | re.S)
        check_drop_edges(name, block, unwind=args == UNWIND_ARGS)
    print("Indexed Vec and round trip match the unindexed MIR in", tree)


def positive(workers):
    inferred_bounds("original")
    check_borrow("proof", ARGS, workers)
    # The covariant pass has no user assumptions. Compare public and private
    # MIR on both sides of refinement, including all const-eval copies.
    for tree in ("body_original", "body_proof"):
        mir(tree, copies=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        body = pool.submit(verify, "body_proof", [*COMMON, *ABORT], functional=True)
        verify("proof", VF)
        body.result()

    # Stage separate unwind checks only after the constant proof succeeds.
    fixed_parameters("verified", "unwind", clients=False)
    add_guard("unwind", "guarded", BOUND)
    direct.install("guarded")
    indexed.add_index("guarded", HERE, SELECTED["Vec"][1], BOUND)
    abort_outcomes("guarded", ("vec/mod.rs", 4), ("raw_vec/mod.rs", 3), ("reborrow.rs", 1),
                   ("round_trip.rs", 1), ("indexed.rs", 4), ("indexed_client.rs", 1), ("slot.rs", 2))
    shutil.copytree("body_proof", "body_unwind")
    Path("body_unwind/loans.rs").write_text((HERE / "loans.rs").read_text())
    for tree in ("unwind", "body_unwind"):
        import_constant(tree)
    audit_assumptions("unwind", allow_bound=True)
    inlined.install("body_unwind")
    audit_assumptions("body_unwind")

    # The ordinary checks above and below keep the unstrengthened invariant.
    # Each scoped run also checks a sibling Vec with a named lifetime.
    # Only the unindexed Vec in this pair includes a token in ownership.
    add_guard("unwind", "guarded_unwind", BOUND)
    direct.install("guarded_unwind")
    indexed.add_index("guarded_unwind", HERE, SELECTED["Vec"][1], BOUND)
    indexed_mir("guarded", ARGS)
    indexed_mir("guarded_unwind", UNWIND_ARGS)
    audit_assumptions("guarded")
    audit_assumptions("guarded_unwind")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        other = pool.submit(verify, "guarded", [*COMMON, *ABORT])
        verify("guarded_unwind", [*COMMON, *UNWIND])
        other.result()
    for tree in ("body_original", "body_unwind"):
        mir(tree, UNWIND_ARGS, copies=True)
    check_borrow("unwind", UNWIND_ARGS, workers)
    print("All covariant private bodies match public MIR in both panic modes")
    print("Only push drops a pending input during cleanup. A second panic terminates.")
    print("Both scalar MIR copies only return the constant. Importing its proved contract.")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        body = pool.submit(verify, "body_unwind", [*COMMON, *UNWIND], functional=True)
        verify("unwind", VF_UNWIND)
        body.result()
        jobs = [pool.submit(inlined.inspect, run, tree, checked)
                for tree in ("original", "body_unwind") for checked in (True, False)]
        for args in (ARGS, UNWIND_ARGS):
            for left, right in (("original", "verified"), ("fixed", "proof"),
                                ("body_original", "body_proof")):
                jobs.append(pool.submit(refine, left, right, args))
        for job in jobs:
            job.result()


def refine(left, right, args):
    log = run(f"Refinement {left} -> {right} ({args.split()[-1]})",
              [*REFINE, args, f"{left}/lib.rs", f"{right}/lib.rs"])
    require("No refinement errors found" in log, log[-1000:])
    copies = right == "body_proof"
    for prefix, names in SELECTED.values():
        for name in names:
            for tag in ("", "vf_") if copies else ("",):
                fn = prefix + tag + name
                require(f"Checking function body {fn}\n" in log, f"Missing refinement of {fn}")
    require(log.count("Entering inlined call of vec::" + MAXIMUM) == (2 if copies else 1),
            "Missing refinement of the slice limit helper")
    if right == "proof":
        # Ghost-only changes can leave the two compiled bodies identical.
        for ty, name, _ in PORTED:
            fn = PREFIX[ty] + name
            require(f"Checking function body {fn}\n" in log or f"Function bodies for {fn} are identical\n" in log,
                    f"Missing refinement of {fn}")
    print("Refinement checked both targets, the nine accessors and the inlined constant")


# Keep the original annotations. Only executable statements change.
CASES = (
    (POP, "decrement", "self.len -= 1;", "", "Cannot prove condition", "assert_unchecked"),
    (POP, "read", "ptr::read(base.add(index))", "ptr::read(base)",
     "No matching heap chunks", "points_to<T>(base"),
    (POP, "none", "Some(last)", "let _lost = ManuallyDrop::new(last); None",
     "Cannot prove condition", "Option::None = std::option::Option::Some"),
    (POP, "empty", "if self.len == 0 {", "if false {",
     "Potential arithmetic underflow", "self.len -= 1"),
    (PUSH, "capacity", "if self.len == self.buf.capacity() {",
     "if self.len == self.buf.capacity() && false {", "Assertion might not hold", "n < cap"),
    (PUSH, "write", "unsafe { ptr::write(end, value) };", "",
     "Cannot prove that", "constructor 'none'"),
    (PUSH, "increment", "self.len += 1;", "self.len += 2;",
     "Potential arithmetic overflow", "self.len += 2"),
    (PUSH, "slot", "ptr::write(end, value)", "ptr::write(end.sub(1), value)",
     "Pointer may be out of bounds", "end.sub(1)"),
    (PUSH, "reference", "&mut *end", "&mut *self.as_mut_ptr()",
     "Cannot prove condition", "Result::Ok(ptr_add_"),
)
# The same form for the ported methods, all checked in the abort-mode proof.
PORTED_CASES = (
    ("from_parts_in", "from_parts_length", "len: length }", "len: capacity }",
     "Cannot prove condition", "Cannot prove length0 = get_vec::Vec_len("),
    ("from_raw_parts_in", "from_raw_parts_capacity", "RawVec::from_raw_parts_in(ptr, capacity, alloc)",
     "RawVec::from_raw_parts_in(ptr, length, alloc)", "Cannot prove condition", "Cannot prove capacity <= capacity_."),
    ("set_len", "set_len_store", "        self.len = new_len;\n", "",
     "Cannot prove condition", "close Vec(t, self1, alloc_id, ptr, capacity, new_len)"),
    ("truncate", "truncate_equal", "if len >= self.len {", "if len > self.len {",
     "No matching heap chunks", "array_at_lft<T>(_, ptr_add_(ptr, len, T_typeid), (length0 - len), _)"),
    ("truncate", "truncate_offset", ".add(len)", ".add(0)",
     "No matching heap chunks", "array_at_lft<T>(_, strip_pointer_metadata(s)"),
    ("truncate", "truncate_length", "            self.len = len;\n", "",
     "Cannot prove condition", "close Vec(t, self2, alloc_id, ptr, capacity, len)"),
    ("swap_remove", "swap_remove_bound", "if index >= len {", "if index > len {",
     "No matching heap chunks", "points_to_at_lft<T>(_, ptr_add_(ptr, index, T_typeid), _)"),
    ("swap_remove", "swap_remove_count", "base_ptr.add(index), 1)", "base_ptr.add(index), 2)",
     "No matching heap chunks", "array_<u8>(ptr_add_(base_ptr, index, T_typeid), (2 * sizeof(T_typeid)), _)"),
    ("swap_remove", "swap_remove_length", "self.set_len(len - 1);", "self.set_len(len);",
     "No matching heap chunks", "vec::Vec<T, A>(t, self1, alloc_id, ptr, capacity, (length0 - 1))"),
    ("try_remove", "try_remove_bound", "if index >= len {", "if index > len {",
     "No matching heap chunks", "array_at_lft<T>(get_std::alloc::alloc_id_t_lft(alloc_id), ptr_add_(base, index, T_typeid), (len - index), _)"),
    ("try_remove", "try_remove_count", "ptr, len - index - 1);", "ptr, len - index);",
     "No matching heap chunks", "((len - index) * sizeof(T_typeid)), _)"),
    ("try_remove", "try_remove_source", "ptr::copy(ptr.add(1), ptr,", "ptr::copy(ptr, ptr.add(1),",
     "Cannot prove condition", "T_typeid), 1, T_typeid) = ptr_add_(ptr_add_("),
    ("try_remove", "try_remove_length", "self.set_len(len - 1);", "self.set_len(len);",
     "No matching heap chunks", "vec::Vec<T, A>(t, self1, alloc_id, base, capacity, (length0 - 1))"),
    ("remove", "remove_wrong_index", "self.try_remove(index)", "self.try_remove(0)",
     "No matching heap chunks", "array_at_lft<T>(get_std::alloc::alloc_id_t_lft(alloc_id), ptr_add_(base, 0, T_typeid), (length0 - 0), _)"),
)


def mutate(source, label, method, old, new):
    shutil.copytree(source, label)
    path = Path(label) / "vec/mod.rs"
    text = path.read_text()
    if method in (POP, PUSH):
        start = text.index("    pub fn " + method + ("(" if method == POP else "<'a>"))
    else:
        start, = (m.start() for m in ported_methods(text, method))
    end = text.index("\n    }\n\n    ///", start)
    require(text.count(old, start, end) == 1, f"Refresh mutant {label}")
    path.write_text(text[:start] + text[start:end].replace(old, new) + text[end:])


def reject(case):
    method, label, old, new, diagnostic, evidence = case
    mutate("proof", label, method, old, new)
    log = run(label, [*VF, f"{label}/lib.rs"], negative=True)
    require(f": error: {diagnostic}" in log and evidence in log and
            f": note: Verifying function '{VEC}{method}'" in log, log[-5000:])
    print(f"Rejected {label}  {diagnostic}  {evidence}")


def reject_unwind(method):
    label = "cleanup_" + method
    loan = "header, 1/2, shorter" if method == POP else "self, 1, v0"
    mutate("unwind", label, method, f"restore_header({loan});", "")
    log = run(label, [*VF_UNWIND, f"{label}/lib.rs"], negative=True)
    require(": error: No matching heap chunks" in log and
            "points_to<raw_vec::RawVec<T, A>>" in log and
            f": note: Function '{VEC}{method}': Function prototype implementation check" in log,
            log[-4000:])
    print(f"Rejected missing header restoration on unwind in {method}")


def mutate_ghost(source, label, file, *changes):
    shutil.copytree(source, label)
    path = Path(label) / file
    text = path.read_text()
    for old, new in changes:
        require(text.count(old) == 1, f"Review {label} near {old!r}")
        text = text.replace(old, new)
    path.write_text(text)


def reject_unchanged_slot():
    # The caller is allowed to replace the element before the inverse runs.
    point = "assert points_to_at_lft(aid.lft, slot, ?replacement);"
    label = "unchanged_slot"
    mutate_ghost("unwind", label, "vec/mod.rs", (point, point + " assert replacement == value;"))
    log = run(label, [*VF_UNWIND, f"{label}/lib.rs"], negative=True)
    require(": error: Assertion might not hold." in log and "assert replacement == value;" in log
            and ": note: Verifying function 'vec::lend_slot'" in log, log[-4000:])
    print("Rejected restoring the inserted value without accounting for replacement")


def check_storage_lemmas():
    # Keep these tests free of local assumptions, imported contracts and
    # selection flags. Use the actual lemmas from the production body proof.
    source = (HERE / "verified/vec/mod.rs").read_text()
    lemmas = indexed.section(source, "lem static_outlives(", "full_borrow_at_lft_to_full_borrow(k, k, t, p);\n}")
    code = "#![no_std]\n/*@\n" + lemmas + "\n@*/\n"
    flags = ["verifast", "-rustc_args", UNWIND_ARGS]
    Path("storage_lemmas.rs").write_text(code)
    log = run("Isolated storage lemmas", [*flags, "-verbose", "1", "storage_lemmas.rs"])
    require("0 errors found" in log and "inconsistency" not in log, log[-2000:])
    for name in ("static_outlives", "move_zst_cell", "lend_zst"):
        check_body(log, name, safe=False)
    print("Storage lemmas", log.strip().splitlines()[-1])

    close = "close full_borrow_content_at_lft::<T>(k, t, p)();"
    convert = "full_borrow_at_lft_to_full_borrow(k, k, t, p);"
    cases = (
        ("static_without_loan", "frac_borrow_lft_incl(k, q, 'static);", "",
         "static_outlives", "Cannot prove lifetime_inclusion(k, lft_of('static_typeid))",
         "ens lifetime_inclusion(k, 'static)"),
        ("zst_nonempty", "req std::mem::size_of::<T>() == 0 &*& points_to_at_lft", "req points_to_at_lft",
         "move_zst_cell", "Cannot prove of_u8s_(T_typeid, nil) = some(v)", "assert of_u8s_::<T>(nil) == some(v)"),
        ("zst_lost_own", close, "leak <T>.own(t, _);\n        " + close,
         "lend_zst", "No matching heap chunks: own(T_typeid)(t, v)", close),
        ("zst_wrong_inverse", "move_zst_cell(k, backing, p);", "move_zst_cell(k, k, p);",
         "lend_zst", "No matching heap chunks: points_to_at_lft<T>(backing, p, _)",
         "close full_borrow_content_at_lft::<T>(backing, t, p)();"),
        ("zst_outlives", convert, convert + "\n    assert lifetime_inclusion(k, backing) == true;",
         "lend_zst", "Cannot prove lifetime_inclusion(k, backing)", "assert lifetime_inclusion(k, backing)"),
    )
    for label, old, new, fn, reason, site in cases:
        path = label + ".rs"
        Path(path).write_text(indexed.change(code, old, new))
        log = run(label, [*flags, path], negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        require(reason in error and site in log and f": note: Verifying function '{fn}'" in log, log[-2000:])
        print("Rejected", label, "in", fn)


def reject_return(label):
    # Test the public success branch after the slot became an ordinary reference.
    close = "close_ref_mut_own::<'a, T>(_t, slot);"
    guard = "std::mem::size_of::<T>() == 0"
    if label == "zst_last_slot":
        test = "assert len + 1 < usize::MAX;"
        reason = "Cannot prove (len0 + 1) < 18446744073709551615"
    else:
        if label == "static_extra_bound":
            guard = "std::mem::size_of::<T>() != 0 && aid.lft == 'static"
        else:
            require(label == "zst_extra_bound", label)
        test = "assert lifetime_inclusion('a, lft_of_type::<A>()) == true;"
        reason = "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))"
    branch = "if " + guard + " { " + test + " }"
    mutate_ghost("unwind", label, "vec/mod.rs", (close, close + "\n                    " + branch))
    log = run(label, [*VF_UNWIND, label + "/lib.rs"], negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    require(reason in error and branch in log and
            f": note: Function '{VEC}{PUSH}': Function prototype implementation check" in log, log[:2500])
    print("Rejected", label, "at the return of the public push prototype")


def reject_strict_limit():
    # A vector can be exactly at the slice limit. Exercise the covariant
    # dependency body with the imported constant and no -allow_assume.
    label = "strict_limit"
    shutil.copytree("body_unwind", label)
    path = Path(label) / "vec/mod.rs"
    text = path.read_text()
    start = text.index("    const unsafe fn vf_len(")
    test = "intrinsics::assume(len <= " + MAXIMUM
    require(text.count(test, start) == 1, "Review the length mutant")
    path.write_text(text[:start] + text[start:].replace(test, test.replace("<=", "<")))
    log = run(label, [*COMMON, *UNWIND, f"{label}/lib.rs"], negative=True)
    require(": error: Cannot prove condition." in log and "get_vec::Vec_len(v) < " in log
            and f": note: Verifying function '{VEC}vf_len'" in log, log[-4000:])
    print("Rejected strict comparison in the covariant Vec::len body")


def reject_overlap(case):
    label, operation, missing = case
    shutil.copytree("body_proof", label)
    path = Path(label) / "loans.rs"
    text = path.read_text()
    opened = "open_full_borrow(f, k, <T>.full_borrow_content(t, slot));"
    require(text.count(opened) == 1, "Review the slot loan client")
    path.write_text(text.replace(opened, opened + "\n                //@ " + operation))
    log = run(label, [*COMMON, *ABORT, f"{label}/lib.rs"], negative=True)
    require(": error: No matching heap chunks: " + missing in log
            and ": note: Verifying function 'loans::replace_then_pop'" in log, log[-4000:])
    print(f"Rejected {label} while the slot is open  {missing}")


def reject_missing_inclusion():
    # Retain the fractional token borrow on both paths. Only the nonzero
    # path needs the final conversion from this resource to an inclusion.
    label = "missing_inclusion"
    slot = "full_borrow_content_at_lft(aid.lft, t, slot)"
    token = "lifetime_token_(qguard, lft_of_type::<A>())"
    mutate_ghost("guarded", label, "vec/mod.rs", (
        f"split_allocator_loan::<A>(k, {slot}, qguard);",
        f"full_borrow_split(k, {slot}, {token});\n    full_borrow_into_frac(k, {token});"))
    log = run(label, [*COMMON, *ABORT, f"{label}/lib.rs"], negative=True)
    require(": error: Cannot prove condition." in log and
            "Cannot prove lifetime_inclusion(k, lft_of_type(A_typeid))" in log and
            ": note: Verifying function 'vec::lend_slot'" in log, log[-4000:])
    print("Rejected missing allocator lifetime derivation in the shared slot conversion")


def reject_index(label):
    if label == "no_index":
        # Without the relation to A, the named region alone is insufficient.
        mutate_ghost("guarded", label, "indexed.rs", ("\n    " + indexed.INCLUSION + " &*&\n", "\n"))
        missing = "lifetime_inclusion(lft_of('r_typeid), lft_of_type(A_typeid))"
        context = f"Function '{indexed.METHOD}{PUSH}': Function prototype implementation check"
    else:
        # A fresh lifetime has a token but no relation to the allocator.
        mutate_ghost("guarded", label, "indexed.rs",
                     ("    {\n        //@ let_lft 'r = ka;",
                      "    //@ let other = begin_lifetime();\n    {\n        //@ let_lft 'r = other;"),
                     ("    //@ lifetime_token_trade_back(part, ka);",
                      "    //@ end_lifetime(other);\n    //@ lifetime_token_trade_back(part, ka);"))
        missing = "lifetime_inclusion(lft_of(typeid_of_lft(other)), lft_of_type(A_typeid))"
        context = "Verifying function 'indexed::witness'"
    log = run(label, [*COMMON, *ABORT, label + "/lib.rs"], negative=True)
    require(any(": error: Cannot prove condition." in line and missing in line for line in log.splitlines())
            and ": note: " + context in log, log[-4000:])
    print("Rejected", label, "in the indexed lifetime proof")


def reject_missing_token():
    label = "missing_token"
    step = "\n    //@ lifetime_token_trade_back(q, ka);"
    mutate_ghost("body_proof", label, "loans.rs", (step, ""))
    log = run(label, [*COMMON, *ABORT, f"{label}/lib.rs"], negative=True)
    require(": error: No matching heap chunks: lifetime_token(func_lft)" in log and
            ": note: Consuming function lifetime token" in log and
            ": note: Verifying function 'loans::token_then_pop'" in log, log[-4000:])
    print("Rejected failure to return the function lifetime token")


def reject_parent_access(early):
    # Both tests use real unwind checking. Losing the end token in the
    # prototype must fail independently of a premature use in the body.
    if early:
        source, label, flags = "guarded_unwind", "early_parent", [*COMMON, *UNWIND]
        old = "let original = core::mem::replace(slot, replacement);"
        new = "//@ assert full_borrow('a, receiver);\n            " + old
        context = "Verifying function 'reborrow::safe_reborrow'"
        resource = "receiver)"
    else:
        source, label, flags = "unwind", "lost_parent", VF_UNWIND
        old, new = "end_child('a, local, receiver, _q_a);", ""
        context = "Function 'reborrow::safe_reborrow': Function prototype implementation check"
        resource = "vec::Vec_full_borrow_content("
    mutate_ghost(source, label, "reborrow.rs", (old, new))
    log = run(label, [*flags, f"{label}/lib.rs"], negative=True)
    require(f": error: No matching heap chunks: full_borrow(lft_of('a_typeid), {resource}" in log
            and ": note: " + context in log, log[-4000:])
    print("Rejected", label, "in the direct safe client")


def reject_allocator_loan(label):
    # The ordinary receiver needs the loan to prove the lifetime inclusion.
    # All configurations must account for the exact fraction borrowed.
    start = "let part = lend_allocator(func_lft, k, ka);"
    end = "recover_allocator(func_lft, k, ka, part);"
    remove_start = ("            //@ " + start + "\n", "")
    remove_end = ("            //@ " + end + "\n", "")
    source, flags = "unwind", VF_UNWIND
    if label == "unfunded_child":
        changes = [remove_start, remove_end]
        error = "Cannot prove lifetime_inclusion(k, lft_of_type(A_typeid))"
    elif label == "parent_loan":
        # The longer loan does imply the child bound, but the client
        # cannot reclaim the token by ending just the child.
        changes = [(start, "let part = lend_allocator(func_lft, 'a, ka);\n"
                           "            //@ lifetime_inclusion_trans(k, 'a, ka);"),
                   (end, "recover_allocator(func_lft, 'a, ka, part);")]
        error = "No matching heap chunks: [_]lifetime_dead_token(lft_of('a_typeid))"
    else:
        source, flags = "guarded_unwind", [*COMMON, *UNWIND]
        if label == "live_allocator":
            changes = [remove_end, (start, start + "\n            //@ " + end)]
            error = "No matching heap chunks: [_]lifetime_dead_token(k)"
        else:
            require(label == "lost_allocator", label)
            changes = [remove_end]
            error = "No matching heap chunks: lifetime_token(func_lft)"
    mutate_ghost(source, label, "reborrow.rs", *changes)
    log = run(label, [*flags, f"{label}/lib.rs"], negative=True)
    require(any(": error:" in line and error in line for line in log.splitlines())
            and ": note: Verifying function 'reborrow::safe_reborrow'" in log
            and (label != "lost_allocator" or ": note: Consuming function lifetime token" in log),
            log[-4000:])
    print("Rejected", label, "in the caller's allocator loan")


def reject_view(label):
    # The zero-sized case can return the slot without learning either
    # inclusion. A nonzero slot still needs evidence about its storage.
    # The outer lifetime is named by the type. The child may only
    # use a shorter region and cannot expose the outer vector early.
    tree, flags = "body_unwind", UNWIND
    if label == "escape_view":
        old = "open_view::<'a, 'b, T, A>(_t, self);"
        new = "assert lifetime_inclusion('b, 'a) == true;\n        " + old
        error = "Cannot prove lifetime_inclusion(lft_of('b_typeid), lft_of('a_typeid))"
        context = "Function 'loans::Loan::<'b, T, A>::push_borrowed': Function prototype implementation check"
    elif label == "missing_view_bound":
        old = "if std::mem::size_of::<T>() != 0 { lifetime_inclusion_trans('a, 'b, r); }"
        new = ""
        error = "Cannot prove sizeof(T_typeid) = 0 || lifetime_inclusion(lft_of('a_typeid), r)"
        context = "Verifying function 'loans::open_view'"
    elif label == "storage_view_bound":
        old = "full_borrow_at_lft_to_full_borrow('a, id.lft, t, slot_ptr);"
        new = old + " assert lifetime_inclusion('a, lft_of_type::<A>()) == true;"
        error = "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))"
        context = "Verifying function 'loans::Loan::<'a, T, A>::push'"
    elif label == "storage_view_restore":
        old = "close contents::<T, A>(t, x, r)();"
        new = "close contents::<T, A>(t, x, id.lft)();"
        error = "No matching heap chunks: loans::contents("
        context = "Verifying function 'loans::Loan::<'a, T, A>::push'"
    elif label == "short_storage":
        tree, flags = "body_proof", ABORT
        old = "(std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, id.lft)) == true;"
        new = "true;"
        error = "Cannot prove sizeof(T_typeid) = 0 || lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id))"
        context = "Verifying function 'loans::storage_loan'"
    elif label in ("zst_view_bound", "zst_view_convert"):
        old = "vec::lend_zst('a, id.lft, t, slot_ptr);"
        context = "Verifying function 'loans::Loan::<'a, T, A>::push'"
        if label == "zst_view_bound":
            new = old + " assert lifetime_inclusion('a, lft_of_type::<A>()) == true;"
            error = "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))"
        else:
            new = "full_borrow_at_lft_to_full_borrow('a, id.lft, t, slot_ptr);"
            error = "Cannot prove lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id))"
    else:
        require(label == "overlap_view", label)
        tree, flags = "body_proof", ABORT
        old = "open_full_borrow(slot_fraction, k, <T>.full_borrow_content(t, slot));"
        new = old + "\n                //@ assert full_borrow(b, contents(t, receiver, support));"
        error = "No matching heap chunks: full_borrow(lft_of('b_typeid), loans::contents("
        context = "Verifying function 'loans::reuse_view'"
    mutate_ghost(tree, label, "loans.rs", (old, new))
    log = run(label, [*COMMON, *flags, f"{label}/lib.rs"], negative=True)
    require(any(": error:" in line and error in line for line in log.splitlines())
            and ": note: " + context in log, log[-4000:])
    print("Rejected", label, "in the nested loan proof")


def reject_round_trip(label):
    # Mutate only the proof, and require a diagnostic from the expected caller.
    tree, fn = "body_unwind", "round_trip::vf_round_trip"
    if label == "stale_value":
        old = "ghost_cell_mutate(key, next);"
        new = "ghost_cell_mutate(key, value);"
        error = "Cannot prove value == replacement"
    elif label == "live_recovery":
        old = "open_lifetime_intersection_token(1, func_lft, local);"
        new = "borrow_end(k, sep(frame, cell));\n            //@ " + old
        error = "No matching heap chunks: [_]lifetime_dead_token(lifetime_intersection(func_lft, local))"
    else:
        tree, fn = "guarded_unwind", "round_trip::round_trip"
        if label == "live_header":
            old = "assert *slot |-> value;"
            new = "assert *x |-> ?too_soon;"
            error = "No matching heap chunks: points_to<vec::Vec<T, A>>(x, _)"
        else:
            require(label == "wrong_pop", label)
            old = "take_prefix(xs, [next]);"
            new = old + "\n            //@ assert popped == Option::Some(value);"
            error = "Assertion might not hold."
    mutate_ghost(tree, label, "round_trip.rs", (old, new))
    log = run(label, [*COMMON, *UNWIND, f"{label}/lib.rs"], negative=True)
    require(any(": error:" in line and error in line and
                (label != "wrong_pop" or "Option::Some(value)" in line) for line in log.splitlines())
            and f": note: Verifying function '{fn}'" in log, log[-4000:])
    print("Rejected", label, "in the exact round trip")


def reject_direct(case):
    label, file, old, new, fn, diagnostic, at = case
    mutate_ghost("guarded_unwind", label, file, (old, new))
    log = run(label, [*COMMON, *UNWIND, label + "/lib.rs"], negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    require(diagnostic in first and at in log and f": note: Verifying function '{fn}'" in log, log[:3000])
    print("Rejected", label, "in", fn)


def reject_limit(method):
    label = "inlined_" + method
    if method == POP:
        old, new, error = "assert n - 1 >= 0;", "assert n - 2 >= 0;", "Cannot prove 0 <= (n - 2)."
    else:
        old, new, error = ("assert n + 1 <= usize::MAX;", "assert n + 2 <= usize::MAX;",
                           "Cannot prove (n + 2) <= 18446744073709551615.")
    mutate_ghost("body_unwind", label, "vec/mod.rs", (old, new))
    log = run(label, [*COMMON, *UNWIND, label + "/lib.rs"], negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    require(error in first and new in log and ": note: Verifying function 'vec::inlined_limits'" in log, log[-2400:])
    print("Rejected", label, "in the inlined MIR bounds proof")


def negative(workers):
    # All mutations have distinct destinations and read only the checked inputs.
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = []

        def submit(fn, *cases):
            jobs.extend(pool.submit(fn, case) for case in cases)

        submit(reject, *CASES, *PORTED_CASES)
        submit(reject_limit, POP, PUSH)
        jobs.extend(pool.submit(inlined.reject, run, case) for case in ("step", "comparison", "panic"))
        submit(reject_unwind, POP, PUSH)
        for test in (reject_unchanged_slot, reject_strict_limit, reject_missing_inclusion, reject_missing_token):
            jobs.append(pool.submit(test))
        submit(reject_return, "zst_last_slot", "zst_extra_bound", "static_extra_bound")
        submit(reject_index, "no_index", "fresh_index")
        submit(reject_parent_access, True, False)
        submit(reject_allocator_loan, "unfunded_child", "parent_loan", "live_allocator", "lost_allocator")
        submit(reject_view, "escape_view", "missing_view_bound", "overlap_view", "zst_view_bound", "zst_view_convert",
               "storage_view_bound", "storage_view_restore", "short_storage")
        submit(reject_round_trip, "stale_value", "live_recovery", "live_header", "wrong_pop")
        submit(reject_direct, *direct.MUTATIONS)
        submit(reject_overlap,
               ("simultaneous_header", "assert *x |-> ?overlap;", "points_to<vec::Vec<T, A>>"),
               ("early_recovery", "borrow_end(k, contents(t, x, lft_of_type::<A>()));", "[_]lifetime_dead_token("))
        for job in jobs:
            job.result()


def main():
    start = time.monotonic()
    value = os.environ.get("VF_VEC_JOBS", "2")
    require(value.isdecimal() and int(value) > 0, "VF_VEC_JOBS must be a positive integer")
    workers = int(value)
    print("Maximum concurrent Vec checks", workers)
    with tempfile.TemporaryDirectory(prefix="vf-vec-") as work:
        os.chdir(work)
        prepare()
        check_storage_lemmas()
        positive(workers)
        negative(workers)
        mutate("verified", "changed", PUSH, "self.len += 1;", "self.len += 2;")
        log = run("Negative refinement", [*REFINE, ARGS, "original/lib.rs", "changed/lib.rs"], negative=True)
        require(f"In function {VEC}{PUSH}," in log and
                "USizeValue 8 1]" in log and "USizeValue 8 2] are not equal" in log, log[-2000:])
        print("Rejected incompatible increment in push_within_capacity")
        os.chdir(HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Vec passed in {time.monotonic() - start:.1f}s, max child RSS {rss} (KiB on Linux)")


if __name__ == "__main__":
    main()
