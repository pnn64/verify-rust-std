"""Check the two-crate drop client. Called from construct.sh in its temporary directory."""
from pathlib import Path
import re
import shutil

import check as c
from indexed import change, section

HERE = Path(__file__).resolve().parent


def clause(text, keyword):
    start = re.search(r"^\s*" + keyword + r" ", text, re.M)
    c.require(start is not None, "Missing " + keyword)
    return text[start.end():text.index(";", start.end()) + 1]


def provider():
    root = Path("provider")
    shutil.copytree("cleanup", root)
    # Only the disposable provider needs to expose these modules and types.
    lib = root / "lib.rs"
    source = lib.read_text()
    for name in ("indexed", "indexed_client", "returned"):
        source = change(source, f"\nmod {name};",
                        f'\n#[unstable(feature = "proofs", issue = "none")]\npub mod {name};')
    source = change(source, "\nmod raw_vec;", "\npub mod raw_vec;")
    lib.write_text(source)
    raw = root / "raw_vec/mod.rs"
    raw.write_text(change(raw.read_text(), "pub(crate) struct RawVec<", "pub struct RawVec<"))
    with (root / "indexed.rs").open("a") as out:
        out.write("\n" + (HERE / "assemble.rs").read_text())

    path = root / "indexed_client.rs"
    original = path.read_text()
    # The wrapper adds one field around the old result. Retain the full
    # precondition, success facts and split unwind postcondition.
    end = "\n/*@\nsafety_proof"
    contract = section(original, "/*@\nreq thread_token", ";\n@*/" + end).removesuffix(end)
    contract = change(contract, "result.original", "result.pair.original")
    contract = change(contract, "result.popped", "result.pair.popped")
    bridge = (HERE / "through.rs").read_text()
    for name, keyword in (("PRE", "req"), ("POST", "ens"), ("UNWIND", "on_unwind_ens")):
        assertion = clause(contract, keyword).replace("currentThread", "t")
        if name == "PRE":
            # The outer contract already names the value stored at x.
            assertion = change(assertion, "*x |-> ?v", "*x |-> v")
        assertion = re.sub(r"\bresult\b", "out", assertion)
        bridge = change(bridge, "INTERNAL_" + name, assertion)
    path.write_text(original + "\n" + change(bridge, "// FUNCTIONAL", contract))
    c.audit_assumptions("provider")


def interface():
    # Build the import only from the provider that has just been checked.
    # No bodies of predicates, concrete fields or layout equations are exported.
    indexed = Path("provider/indexed.rs").read_text()
    code = Path("provider/indexed_client.rs").read_text()
    parts = section(indexed, "pred parts<T, A>", ") =").removesuffix(" =")
    assemble = section(indexed, "pub unsafe fn assemble", "\n{").removesuffix("\n{")
    assemble = change(assemble, "pub unsafe fn assemble<'r, T, A: Allocator + 'r>",
                      "unsafe fn assemble<'r, T, A>")
    assemble = change(assemble, " -> Vec<'r, T, A>\n", " -> Vec<'r, T, A>;\n")
    assemble = change(assemble, "buf: RawVec<", "buf: raw_vec::RawVec<")
    answer = section(code, "fix answer<T>", " {").removesuffix(" {")
    through = section(code, "pub fn through", "-> Answer<T>")
    # Late-bound regions follow type arguments in the pinned MIR frontend.
    through = change(through, "pub fn through<'a, 'r, T, A: Allocator>", "fn through<T, A, 'a, 'r>")
    through = change(through, "&'a mut Vec<", "&'a mut indexed::Vec<")

    def exported(lemma, keyword):
        text = section(code, "lem " + lemma + "<", "\n{")
        term = clause(text, keyword)
        term = re.sub(r"\bt\b", "currentThread", term)
        return re.sub(r"\bout\b", "result", term)

    spec = f"""mod raw_vec {{ struct RawVec<T, A>; }}
mod indexed {{
    struct Vec<'r, T, A>;
    //@ {parts};
    {assemble}
}}
mod indexed_client {{
    struct Answer<T>;
    //@ {answer};
    {through};
    /*@
    req {exported("enter", "req")}
    @*/
    /*@
    ens {exported("success", "ens")}
    @*/
    /*@
    on_unwind_ens {exported("failure", "ens")}
    @*/
}}
"""
    return re.sub(r"\b(indexed|indexed_client|raw_vec)::", r"provider::\1::", spec)


def check_mir(code, name):
    body = section(code, "fn " + name + "(", "\n}")
    c.require("through::<T, A>(" in body and "core::mem::drop::<provider::indexed::Vec" in body,
              "Missing call or normal drop in " + name)
    for local in ("x", "pending"):
        place, = re.findall(rf"debug {local} => (_\d+);", body)
        cleanup = rf"bb\d+ \(cleanup\): \{{\s*drop\({place}\) -> \[return: bb\d+, unwind terminate\(cleanup\)\];"
        c.require(re.search(cleanup, body), f"Missing cleanup drop of {local} in {name}")


def check_client(tool):
    spec = interface()
    Path("provider.rsspec").write_text(spec)
    Path("consumer.rs").write_text((HERE / "consumer.rs").read_text())
    rustc = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib"]
    c.run("Provider metadata", [*rustc, "--crate-name", "provider", "--emit=metadata", "provider/lib.rs"])
    link = "provider=libprovider.rmeta"
    c.run("Consumer MIR", [*rustc, "--extern", link, "--emit=mir", "consumer.rs"])
    mir = Path("consumer.mir").read_text()
    for name in ("owned", "construct"):
        check_mir(mir, name)

    verify = [tool, "-verbose", "1", "-extern_spec", "provider=provider.rsspec",
              "-rustc_args", c.UNWIND_ARGS + " --extern " + link, "consumer.rs"]
    log = c.run("Consumer with implicit drops", verify)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    for name, count in (("owned", 5), ("construct", 9), ("scoped_use", 2), ("move_out", 1)):
        c.check_body(log, name, safe=name == "owned")
        body = log.partition(f"Verifying function '{name}'")[2].split("Verifying function '", 1)[0]
        c.require(body.count("Executing return statement") == count, "Review exits of " + name)
    print(log.strip().splitlines()[-1])
    check_mutations(spec, verify)


def check_mutations(spec, verify):
    # Only alter the import in negative runs. A missing guarantee must
    # fail at its actual use in the Rust client, including cleanup MIR.
    vec = " &*& <provider::indexed::Vec<'r, T, A>>.own(currentThread, after)"
    missing = "No matching heap chunks: own(provider::indexed::Vec_type_info("
    pending = "<provider::indexed_client::Answer<T>>.own(currentThread, result) &*&"
    for label, old, new, diagnostic, location in (
        ("Lost vector on unwind", vec + ";", ";", missing, "*to_drop |-> ?v"),
        ("Lost vector on return", vec + " &*&", " &*&", missing, "<T>.own(t, value)"),
        ("Lost pending answer", pending, "", "No matching heap chunks: own(provider::indexed_client::Answer_type_info(",
         "*to_drop |-> ?v"),
        ("Swapped answer", "answer(value, replacement)", "answer(replacement, value)",
         "Cannot prove condition.", "result == provider::indexed_client::answer(value, replacement)"),
    ):
        Path("provider.rsspec").write_text(change(spec, old, new))
        log = c.run(label, verify, negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        c.require(diagnostic in error and location in log and ": note: Verifying function 'owned'" in log, log[-3000:])
        print(error)
    Path("provider.rsspec").write_text(spec)

    consumer = Path("consumer.rs")
    original = consumer.read_text()
    consumer.write_text(change(original, "lifetime_inclusion('r, lft_of_type::<A>()) == true &*&", ""))
    log = c.run("Missing construction bound", verify, negative=True)
    c.require("Cannot prove lifetime_inclusion(lft_of('r_typeid), lft_of_type(A_typeid))" in log and
              ": note: Verifying function 'construct'" in log, log[-3000:])
    consumer.write_text(original)


def check(tool):
    provider()
    verify = [tool, "-skip_specless_fns", "-verbose", "1", *c.UNWIND, "provider/lib.rs"]
    log = c.run("Provider with unwind", verify)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    for name in (c.indexed.METHOD + c.PUSH, c.indexed.METHOD + c.POP,
                 "indexed_client::round_trip", "indexed_client::through"):
        c.check_body(log, name, safe=True)
    for name in ("indexed::assemble", "indexed::recover", "indexed_client::enter",
                 "indexed_client::success", "indexed_client::failure"):
        c.check_body(log, name, safe=False)
    print(log.strip().splitlines()[-1])
    check_client(tool)

    # Break the proof on the exporting side as well. This failed provider
    # never supplies an interface to the consumer.
    path = Path("provider/indexed_client.rs")
    original = path.read_text()
    path.write_text(change(original, "\n    indexed::recover::<'r, T, A>(t, x);", ""))
    log = c.run("Missing recovery in provider", verify, negative=True)
    c.require("No matching heap chunks: points_to<indexed::Vec<'r, T, A>>(x, _)" in log and
              ": note: Verifying function 'indexed_client::failure'" in log, log[-3000:])
    path.write_text(original)
