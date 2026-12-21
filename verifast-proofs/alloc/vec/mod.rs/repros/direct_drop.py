"""Check the direct stack client with a closed unwind postcondition."""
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
from repros import backing, closed, modular, pending

HERE = c.HERE / "repros"
MODES = ("abort", "unwind")
TRIP = pending.TRIP
INDEX = "indexed.rs"


def bridge(source):
    # Reuse the three entailment proofs directly at the round trip, with
    # no extra Rust call. Only the return type gains a transparent field.
    template = (HERE / "through.rs").read_text()
    rules = "#[repr(transparent)]\n" + section(template, "pub struct Answer<T>", "\n@*/")
    header = """.own(t, after) &*&
        indexed::buffer(after) == indexed::buffer(v) &*& indexed::length_of(after) == indexed::length_of(v)"""
    c.require(rules.count(".own(t, after)") == 2, "Review both exits of the bridge")
    rules = rules.replace(".own(t, after)", header)
    rules = change(rules, "lem enter<", """lem unpack<T>(t: thread_id_t, out: Answer<T>, a: T, b: T)
    req <indexed_client::Answer<T>>.own(t, out) &*& out == answer(a, b);
    ens <T>.own(t, a) &*& <T>.own(t, b);
{
    open <indexed_client::Answer<T>>.own(t, out);
    open <returned::Returned<T, std::option::Option<T>>>.own(t, out.pair);
    open <std::option::Option<T>>.own(t, out.pair.popped);
}

lem enter<""")
    source = change(source, "-> Returned<T, Option<T>>", "-> Answer<T>")
    source = change(source, "result.original", "result.pair.original")
    source = change(source, "result.popped", "result.pair.popped")
    for result in ("Returned { original, popped: Some(replacement) }", "Returned { original, popped }"):
        source = change(source, result, "Answer { pair: " + result + " }")
    for name, keyword in (("PRE", "req"), ("POST", "ens"), ("UNWIND", "on_unwind_ens")):
        assertion = modular.clause(source.split("pub(crate) fn round_trip")[1], keyword).replace("currentThread", "t")
        if name == "PRE":
            assertion = change(assertion, "*x |-> ?v", "*x |-> v")
        rules = change(rules, "INTERNAL_" + name, re.sub(r"\bresult\b", "out", assertion))
    old = section(source, "/*@\nsafety_proof", "\n@*/")
    proof = section(template, "/*@\nsafety_proof", "\n@*/")
    text = change(source, old, proof)
    text = change(text, "pub(crate) fn round_trip", rules + "\n\npub fn round_trip")
    return text


def ordinary(trip):
    # The unindexed proof must frame the exact support supplied by
    # ownership. It cannot consume a free allocator lifetime bound.
    source = pending.without_index(trip)
    source = change(source, "    ens " + c.indexed.INCLUSION + " &*& 0 <= v.len", "    ens 0 <= v.len")
    support = "vec::backing::<T>(id.lft, cap)()"
    source = change(source, "<T>.own(t, replacement);\n{\n    open <vec::Vec",
                    "<T>.own(t, replacement) &*& " + support + ";\n{\n    open <vec::Vec")
    old = "req " + c.indexed.INCLUSION + " &*&"
    c.require(source.count(old) == 2, "Review support on both exits")
    return source.replace(old, "req " + support + " &*&")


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
    index = root / INDEX
    code = change(index.read_text(), "use crate::vec::" + c.MAXIMUM + ";", "")
    code = change(code, c.MAXIMUM + "::<T>()", "crate::vec::" + c.MAXIMUM + "::<T>()")
    trip = (root / TRIP).read_text()
    cleanup = (HERE / "cleanup.rs").read_text()
    lemmas = "/*@\n" + section(cleanup, "pred failed", "\n@*/")
    unwind = modular.clause(trip, "on_unwind_ens").replace("currentThread", "t")
    code += "\n" + change(lemmas, "// ROUND_TRIP_UNWIND", unwind) + "\n"
    recovery = pending.without_index(lemmas).replace(c.indexed.INCLUSION + " &*& ", "")
    unindexed = (root / "round_trip.rs").read_text()
    prefix = section(unindexed, "lem take_prefix<T>", "\n}")
    recovery = change(recovery, "pred failed", prefix + "\n\npred failed")
    recovery = change(recovery, "round_trip::take_prefix(", "take_prefix(")
    recovery = change(recovery, "// ROUND_TRIP_UNWIND", pending.without_index(unwind))
    build = (HERE / "assemble.rs").read_text().replace("assemble", "build").replace("Allocator + 'r", "Allocator")
    build = change(build, ".own(currentThread, result);",
                   ".own(currentThread, result) &*& buffer(result) == buf &*& length_of(result) == n;")
    original = section(cleanup, "unsafe fn build", "\n}")
    c.require(c.indexed.GHOST.sub("", build[build.index("unsafe fn build"):]).split()
              == c.indexed.GHOST.sub("", original).split(), "Changed executable build")
    access = """/*@
fix buffer<'r, T, A>(v: Vec<'r, T, A>) -> raw_vec::RawVec<T, A> { v.buf }
fix length_of<'r, T, A>(v: Vec<'r, T, A>) -> usize { v.len }
@*/
"""
    index.write_text(code + access + build)
    vec.write_text(vec.read_text() + "\n" + recovery + "\n" + pending.without_index(access))
    for base in (root, Path("fixed")):
        raw = base / "raw_vec/mod.rs"
        raw.write_text(change(raw.read_text(), "pub(crate) struct RawVec<", "pub struct RawVec<"))
    source = lib.read_text()
    for name in ("indexed", "indexed_client", "returned", "round_trip"):
        source = change(source, f"\nmod {name};", f'\n#[unstable(feature = "proofs", issue = "none")]\npub mod {name};')
    lib.write_text(change(source, "\nmod raw_vec;", "\npub mod raw_vec;"))
    wrapped = bridge(trip)
    (root / TRIP).write_text(wrapped)
    (root / "round_trip.rs").write_text(ordinary(wrapped))
    pending.baseline("jobs", "production", "original")
    for panic in MODES:
        name = "jobs_" + panic
        shutil.copytree(root, name)
        if panic == "abort":
            c.abort_outcomes(name, (closed.VEC, 4), ("raw_vec/mod.rs", 3), ("round_trip.rs", 1),
                             (INDEX, 4), (TRIP, 1))
        else:
            c.import_constant(name)
        c.audit_assumptions(name)


def export(tree, ordinary):
    module, client = ("vec", "round_trip") if ordinary else ("indexed", "indexed_client")
    vector = Path(tree, closed.VEC if ordinary else INDEX).read_text()
    code = Path(tree, client + ".rs").read_text()
    params = "T, A" if ordinary else "'r, T, A"
    extra = ""
    if not ordinary:
        parts = section(vector, "pred parts<T, A>", ") =").removesuffix(" =")
        build = section(vector, "pub unsafe fn build", "\n{").removesuffix("\n{")
        build = change(build, "pub unsafe fn build<'r, T, A: Allocator>", "unsafe fn build<'r, T, A>")
        build = change(build, " -> Vec<'r, T, A>\n", " -> Vec<'r, T, A>;\n")
        build = change(build, "buf: RawVec<", "buf: raw_vec::RawVec<")
        extra = f"    //@ {parts};\n    {build}\n"

    # MIR orders late-bound regions after the type arguments.
    call = section(code, "pub fn round_trip", "-> Answer<T>")
    args = "T, A, 'a" if ordinary else "T, A, 'a, 'r"
    call = change(call, f"pub fn round_trip<'a, {params}: Allocator>", f"fn round_trip<{args}>")
    call = change(call, "&'a mut Vec<", f"&'a mut {module}::Vec<")

    def fix(text, name):
        return section(text, "fix " + name + "<", " {").removesuffix(" {")

    def exported(lemma, keyword):
        text = section(code, "lem " + lemma + "<", "\n{")
        term = modular.clause(text, keyword)
        term = re.sub(r"\bt\b", "currentThread", term)
        return re.sub(r"\bout\b", "result", term)

    unpack = section(code, "lem unpack<T>", "\n{").removesuffix("\n{")
    unpack = change(unpack, "b: T)\n", "b: T);\n")
    spec = f"""mod {module} {{
    struct Vec<{params}>;
    //@ {fix(vector, "buffer")};
    //@ {fix(vector, "length_of")};
{extra}}}
mod {client} {{
    struct Answer<T>;
    //@ {fix(code, "answer")};
    /*@
    {unpack}
    @*/
    {call};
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
    return re.sub(r"\b(indexed|indexed_client|raw_vec|round_trip|vec)::", r"provider::\1::", spec)


def interface(tree):
    return "mod raw_vec { struct RawVec<T, A>; }\n" + export(tree, False) + export(tree, True)


def caller():
    source = (Path(__file__).parent / "direct_drop.rs").read_text()
    both = source[source.index("pub fn twice"):]
    plain = pending.without_index(both)
    plain = change(plain, "pub fn twice", "pub fn twice_plain")
    plain = plain.replace("crate::round_trip::", "provider::round_trip::")
    plain = plain.replace(" A>, Answer<T>>", " A>, provider::round_trip::Answer<T>>")
    plain = change(plain, "lem release", "lem release_plain")
    finish = section((HERE / "cleanup.rs").read_text(), "unsafe fn finish", "\n}")
    code = change(source, "// FINISH", finish) + "\n" + plain

    def body(text):
        text = section(text, "unsafe fn construct", "\n}")
        body = c.indexed.GHOST.sub("", text[text.index("\n{"):])
        return re.sub(r"//[^\n]*", "", body).split()

    c.require(body(code) == body((HERE / "construct.rs").read_text()), "Changed construction steps")
    return code


def provider_command(tree, panic, verbose=False):
    return [str(closed.BIN / "verifast"), "-skip_specless_fns", *(["-verbose", "1"] if verbose else []),
            *(c.ABORT if panic == "abort" else c.UNWIND), tree + "/lib.rs"]


def client_command(panic, spec="provider.rsspec", client="consumer.rs", verbose=False):
    flags = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    return [str(closed.BIN / "verifast"), *(["-verbose", "1"] if verbose else []),
            "-extern_spec", "provider=" + spec, *(["-ignore_unwind_paths"] if panic == "abort" else []),
            "-rustc_args", flags + " --extern provider=libprovider.rmeta", client]


def body(mir, name):
    return section(mir, "fn " + name + "(", "\n}")


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    code = closed.rustc("jobs_" + panic, args)
    reference = closed.rustc("production", args)
    c.check_constant(code)
    for mir in (code, reference):
        c.indexed.compare_mir(mir.replace("indexed_client::Answer", "round_trip::Answer"), c.SELECTED["Vec"][1])
    for name in ("build", "indexed_client::round_trip", "round_trip::round_trip"):
        text = body(code, name)
        c.require(text == body(reference, name), "Changed provider MIR for " + name)
        if name != "build":
            for call in ("::push_within_capacity(", "core::mem::replace::<T>(", "::pop("):
                c.require(text.count(call) == 1, "Review " + call + " in " + name)
    print("Both round trips match the callers compiled against production methods in", panic)


def check_mir(mir, panic):
    indexed = body(mir, "twice")
    plain = body(mir, "twice_plain")
    c.require(indexed.replace("provider::indexed::Vec<'_, ", "provider::vec::Vec<")
              .replace("indexed_client::", "round_trip::") == plain.replace("fn twice_plain(", "fn twice("),
              "Different repeated calls in " + panic)
    for name, calls, cleanup in (
        ("construct", ("build::", "provider::indexed_client::round_trip::", "finish::"), ["x", "replacement", "value"]),
        ("finish", ("core::mem::drop::<V>",), ["pending"]),
        ("scoped_use", ("construct::",), ["out", "input"]),
        ("twice", ("provider::indexed_client::round_trip::",), ["first", "x", "d", "c"]),
        ("twice_plain", ("provider::round_trip::round_trip::",), ["first", "x", "d", "c"]),
    ):
        text = body(mir, name)
        for call in calls:
            count = 2 if name.startswith("twice") else 1
            c.require(text.count("= " + call) == count, "Review " + call + " in " + name)
        ids = {local: var for var, local in re.findall(r"debug (\w+) => (_\d+);", text)}
        drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", text)
        c.require([ids.get(local) for local in drops] == ([] if panic == "abort" else cleanup),
                  "Review cleanup in " + name)


def exits(log, panic, name, unwind, *, safe=False, abort=1):
    c.check_body(log, name, safe=safe)
    text = log.partition("Verifying function '" + name + "'")[2].split("Verifying function '", 1)[0]
    c.require(text.count("Executing return statement") == (abort if panic == "abort" else unwind),
              "Review exits of " + name)


def verify(panic):
    tree = "jobs_" + panic
    log = c.run("Provider " + panic, provider_command(tree, panic, True))
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2400:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in (*c.SELECTED.values(), (c.indexed.METHOD, c.SELECTED["Vec"][1])):
        for name in names:
            c.check_body(log, prefix + name, safe=True)
    exits(log, panic, "indexed::build", 1)
    for module, client in (("indexed", "indexed_client::"), ("vec", "round_trip::")):
        exits(log, panic, module + "::recover", 2, abort=2)
        for name, count in (("enter", 1), ("success", 1), ("failure", 4), ("unpack", 1)):
            exits(log, panic, client + name, count, abort=count)
        exits(log, panic, client + "round_trip", 6, safe=True, abort=2)
    print(log.strip().splitlines()[-1])

    # Generate the import from this checked tree. No skip option in the consumer.
    root = Path("client_" + panic)
    root.mkdir()
    (root / "provider.rsspec").write_text(interface(tree))
    (root / "consumer.rs").write_text(caller())
    if panic == "abort":
        c.abort_outcomes(root, ("consumer.rs", 2))
    c.audit_assumptions(root)
    flags = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    rustc = ["rustc", "+nightly-2026-09-25", *flags.split(), "--crate-type=lib"]
    c.run("Metadata " + panic, [*rustc, "--crate-name", "provider", "--emit=metadata", "../" + tree + "/lib.rs"], cwd=root)
    c.run("Caller MIR " + panic, [*rustc, "--extern", "provider=libprovider.rmeta", "--emit=mir", "consumer.rs"], cwd=root)
    check_mir((root / "consumer.mir").read_text(), panic)
    log = c.run("Consumer " + panic, client_command(panic, verbose=True), cwd=root)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2400:])
    for name, count in (("finish", 3), ("construct", 8), ("scoped_use", 12), ("twice", 13), ("twice_plain", 13),
                        ("release", 1), ("release_plain", 1)):
        exits(log, panic, name, count, safe=name.startswith("twice"))
    print(log.strip().splitlines()[-1])


def controls():
    # Match the diagnostic, the assertion where it fails and the enclosing proof.
    missing = "No matching heap chunks: "
    drop = "*to_drop |-> ?v"
    normal = "<V>.own(currentThread, v) &*& <P>.own(currentThread, pending)"
    yield ("restore", TRIP, "    indexed::recover::<'r, T, A>(t, x);", "",
           missing + "points_to<indexed::Vec", "assert *x |-> ?last;", "indexed_client::failure")
    yield ("unpack", TRIP, "    open <std::option::Option<T>>.own(t, out.pair.popped);", "",
           missing + "own(T_typeid)(t, b)", "<T>.own(t, b)", "indexed_client::unpack")
    yield ("support", "round_trip.rs", "req vec::backing::<T>(id.lft, cap)() &*& v.len", "req v.len",
           missing + "vec::backing(", "backing::<T>(alloc_id.lft, capacity)();", "round_trip::failure")
    yield ("spare", INDEX, "tail_ == cons(some(replacement), tail(spare))", "tail_ == spare",
           "Cannot prove cons(some(nth((len - 1), prefix)), rest) = spare", "tail_ == spare", "indexed::recover")
    yield ("result", "round_trip.rs", "    out == answer(value, replacement);", "    out == answer(replacement, value);",
           "Cannot prove out = round_trip::answer(", "out == answer(replacement, value);", "round_trip::success")

    spec = "provider.rsspec"
    for label, module, args in (("named", "indexed", "'r, T, A"), ("plain", "vec", "T, A")):
        owner = f"<provider::{module}::Vec<{args}>>.own(currentThread, after) &*&"
        mark = f"provider::{module}::"
        lost = missing + "own(" + mark + "Vec_type_info("
        method = "construct" if label == "named" else "twice_plain"
        for exit_name, kind in (("return", "ens"), ("cleanup", "on_unwind_ens")):
            before = "\n    " + kind + " thread_token(currentThread) &*& *x |-> ?after &*& "
            diagnostic, where = lost, drop if exit_name == "cleanup" else normal
            if exit_name == "return" and label == "plain":
                diagnostic, where = missing + "@(@(@provider::vec::Vec_own", "*x |-> ?v"
            yield label + "_" + exit_name, spec, before + owner, before, diagnostic, where, method
        # Match only the normal edge. The unwind edge ends with a semicolon.
        buf = f"{mark}buffer(after) == {mark}buffer(v) &*&"
        size = f"{mark}length_of(after) == {mark}length_of(v) &*&"
        for projection, keep in (("buffer", size), ("length_of", buf)):
            fn = mark + projection
            yield (label + "_" + projection, spec, buf + " " + size, keep, "Cannot prove " + fn + "(",
                   fn + "(result.vec)", "twice" if label == "named" else "twice_plain")
    for module, use, method in (("indexed_client", normal, "construct"), ("round_trip", drop, "twice_plain")):
        answer = f"<provider::{module}::Answer<T>>.own(currentThread, result) &*&"
        yield (module + "_owner", spec, answer, "", missing + f"own(provider::{module}::Answer_type_info(",
               use, method)
    client = "consumer.rs"
    yield ("swapped", client, "p.value, p.replacement", "p.replacement, p.value",
           " = provider::indexed_client::answer(", "answer(value, replacement)", "scoped_use")
    yield ("static", client, "construct/*@::<'r, T, A>@*/", "construct/*@::<'static, T, A>@*/",
           "Cannot prove lifetime_inclusion(lft_of('static_typeid)", c.indexed.INCLUSION, "scoped_use")
    yield ("second", client, "provider::round_trip::round_trip(&mut x, c, d)", "provider::round_trip::round_trip(&mut x, d, c)",
           "Cannot prove get_Both_second(", "result.second == provider::round_trip::answer(c, d)", "twice_plain")
    yield ("release", client, "provider::indexed_client::unpack(t, pair.second, c, d);", "",
           missing + "own(T_typeid)(t, c)", "<T>.own(t, c)", "release")


def negative(case):
    label, file, old, new, diagnostic, location, function = case
    if file in ("consumer.rs", "provider.rsspec"):
        root = Path("client_unwind")
        target = label + Path(file).suffix
        (root / target).write_text(change((root / file).read_text(), old, new))
        cmd = client_command("unwind", spec=target) if file.endswith("rsspec") else client_command("unwind", client=target)
        log = c.run(label, cmd, cwd=root, negative=True)
    else:
        c.mutate_ghost("jobs_unwind", label, file, (old, new))
        c.audit_assumptions(label)
        log = c.run(label, provider_command(label, "unwind"), negative=True)
    lines = log.splitlines()
    pos = next((i for i, line in enumerate(lines) if ": error:" in line), -1)
    c.require(0 <= pos < len(lines) - 1 and diagnostic in lines[pos] and location in lines[pos + 1]
              and ": note: Verifying function '" + function + "'" in log, log[:3000])
    print("Rejected", label, "in", function)


def probes():
    # The same Option is available to source annotations but not sibling specs.
    path = Path("probe.rs")
    path.write_text("""#![no_std]
unsafe fn tiny<T>(a: T) -> Option<T>
//@ req true;
//@ ens result == std::option::Option::Some(a);
//@ on_unwind_ens false;
{ Some(a) }
""")
    vf = [str(closed.BIN / "verifast"), "-rustc_args", c.UNWIND_ARGS]
    log = c.run("Source Option", [*vf, "-verbose", "1", str(path)])
    c.check_body(log, "tiny", safe=False)
    Path("option.rsspec").write_text("//@ pred typed<T>(o: std::option::Option<T>);\n")
    log = c.run("Imported Option", [*vf, "-extern_spec", "provider=option.rsspec", str(path)], negative=True)
    c.require("option.rsspec(1," in log and "No such inductive type, class, or interface: 'std::option::Option'" in log, log)
    path.write_text("#![no_std]\npub struct Pair<T> { pub original: T, pub popped: Option<T> }\n")
    log = c.run("Public Option field", [*vf, str(path)], negative=True)
    c.require("default .share predicate conjunct for field popped" in log and
              "Expressing shared ownership of an enum value is not yet supported" in log, log)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    probes()
    stage()
    cases = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, MODES))
        refinements = [pool.submit(pending.refine, panic) for panic in MODES] if workers > 2 else []
        # The checked abort constant precedes its import by the unwind proof.
        for panic in MODES:
            verify(panic)
        for job in refinements:
            job.result()
        if not refinements:
            list(pool.map(pending.refine, MODES))
        c.require(interface("jobs_abort") == interface("jobs_unwind"), "Different exported contracts")
        list(pool.map(negative, cases))
    print(f"Direct calls passed. 4 proofs, 2 refinements, {len(cases)} rejected mutations and 3 interface probes.")


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-direct-drop-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
