"""Check the allocator loan with unwinding enabled. Called by transport.sh."""
from pathlib import Path
import re

import check as c
from indexed import change, section
from repros import field
from repros.modular import clause

HERE = Path(__file__).resolve().parent
ROOT = Path("body_unwind")


def stage():
    # Keep the actual covariant declarations, both target copies and the
    # allocator lending proofs. Expose only the wrapper and its result.
    lib = ROOT / "lib.rs"
    text = lib.read_text()
    for module in ("returned", "round_trip"):
        text = change(text, f"\nmod {module};",
                      f'\n#[unstable(feature = "proofs", issue = "none")]\npub mod {module};')
    lib.write_text(text)
    for module, file in (("vec", "unwind_vec.rs"), ("raw_vec", "unwind_raw.rs")):
        with (ROOT / module / "mod.rs").open("a") as out:
            out.write("\n" + (HERE / file).read_text())

    # Answer is the same result wrapper used by the construction proof.
    # Derive all three inner clauses directly from the selected vf_round_trip.
    path = ROOT / "round_trip.rs"
    code = path.read_text()
    answer = section((HERE / "through.rs").read_text(), "pub struct Answer", "\n}\n\nlem enter")
    answer = answer.removesuffix("\n\nlem enter")
    proof = (HERE / "unwind_call.rs").read_text()
    spec = section(code.split("unsafe fn vf_round_trip", 1)[1], "/*@\nreq thread_token", "\n{")
    spec = spec.removesuffix("\n{").rstrip()
    spec = change(change(spec, "result.original", "result.pair.original"), "result.popped", "result.pair.popped")
    for name, keyword in (("PRE", "req"), ("POST", "ens"), ("UNWIND", "on_unwind_ens")):
        assertion = clause(spec, keyword).replace("currentThread", "t")
        if name == "PRE":
            # active has already named the vector, allocation and lists.
            assertion = re.sub(r"\?(v|id|p|cap|n|xs|spare)\b", r"\1", assertion)
        proof = change(proof, "INTERNAL_" + name, re.sub(r"\bresult\b", "out", assertion))
    # enter derives the extra pure fact from active. The consumer only
    # sees the opaque predicate and the contracts proved by these lemmas.
    spec = change(spec, "v.len == n &*&", "v.len == n &*&\n    lifetime_inclusion('a, id.lft) == true &*&")
    path.write_text(code + "\n" + change(change(proof, "// ANSWER", answer), "// FUNCTIONAL", spec))


def interface():
    # Only use this after verification. Hide allocation IDs behind an
    # abstract type. The consumer may transport an ID but cannot inspect it.
    vec = (ROOT / "vec/mod.rs").read_text()
    trip = (ROOT / "round_trip.rs").read_text()

    def decl(name, head="pred", ending=" ="):
        proto = section(vec, head + " " + name + "<", ending).removesuffix(ending)
        proto = re.sub(r"\bVec<", "vec::Vec<", proto)
        return proto.replace("alloc_id_t", "allocation")

    resume = change(decl("resume", "lem", "\n{"), ")\n    nonghost_callers_only",
                    ");\n    nonghost_callers_only")
    lend = section(vec, "pub unsafe fn lend<", "\n{").removesuffix("\n{")
    lend = change(lend, "pub unsafe fn lend<'a, 'b: 'a, T, A: Allocator>", "fn lend<'a, 'b, T, A>")
    lend = change(lend, "-> Vec<T, &'a A>", "-> vec::Vec<T, &'a A>;")
    lend = change(lend, "mut Vec<", "mut vec::Vec<")
    # The provider proves lend cannot unwind. Give the client an extra
    # setup failure path so it must also check both pending input drops.
    # cancel derives the corresponding returned buffer from ordinary input.
    cancel = section(vec, "lem cancel<", "\n{")
    pre = clause(cancel, "req").replace("t, x,", "currentThread, x,")
    c.require(clause(lend, "req").endswith(pre), "Review setup failure resources")
    post = change(clause(cancel, "ens"), "(t, x,", "(currentThread, x,")
    post = change(post, "spare, b);", "spare, 'b);")
    lend = change(lend, "//@ on_unwind_ens false;", f"/*@\non_unwind_ens [q]lifetime_token('b) &*& {post}\n@*/")

    answer = section(trip, "fix answer<T>", " {").removesuffix(" {")
    apply = section(trip, "pub unsafe fn apply", "-> Answer<T>")
    apply = change(apply, "pub unsafe fn apply<'a, T, A: Allocator>", "fn apply<T, A, 'a>")
    apply = change(apply, "*mut Vec<", "*mut vec::Vec<")

    def exported(lemma, keyword):
        text = section(trip, "lem " + lemma + "<", "\n{")
        term = re.sub(r"\bt\b", "currentThread", clause(text, keyword))
        return re.sub(r"\bout\b", "result", term)

    spec = f"""mod vec {{
    struct Vec<T, A>;
    //@ abstract_type allocation;
    /*@
    {decl("ready")};
    {decl("active")};
    {decl("returned_buffer")};
    {decl("same_header", "fix", " {")};
    {resume}
    @*/
    {lend}
}}
mod round_trip {{
    struct Answer<T>;
    //@ {answer};
    {apply};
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
    return re.sub(r"\b(vec|round_trip)::", r"provider::\1::", spec)


def check_mir(code):
    handle = field.mir_function(code, "handle")
    scope = field.mir_function(code, "scope")
    run = field.mir_function(code, "run")
    answer, = re.findall(r"debug answer => (_\d+);", scope)
    c.require(scope.count("drop(") == scope.count(f"drop({answer})") == 3
              and scope.index("handle::") < scope.index("::take(") < scope.index("::unwrap("),
              "Review implicit drops of the result option")
    guard = re.search(r"ManuallyDrop::<(?:provider::vec::)?Vec<T, &A>>::new\(", handle)
    c.require(guard and 0 < handle.index("lend::") < guard.start() < handle.index("apply::"),
              "Temporary vector must be protected before the call")
    pair, = re.findall(r"debug pair => (_\d+);", handle)
    for index in (0, 1):
        c.require(re.search(rf"bb\d+ \(cleanup\): \{{\s*drop\(\({pair}\.{index}: T\)\)", handle),
                  f"Missing cleanup for input {index}")
    c.require(handle.count("drop(") == 2 and "drop(" not in run and run.count("scope::") == 1
              and scope.count("handle::") == 1
              and handle.count("read::<") == 1 and run.count("read::<") == 1,
              "Review aggregate moves or cleanup")


def check(tool, verified):
    for fn in ("raw_vec::lend_field", "vec::lend", "vec::retire", "vec::resume", "vec::cancel",
               "round_trip::apply", "round_trip::enter", "round_trip::success", "round_trip::failure"):
        c.check_body(verified, fn, safe=False)
    rustc = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib"]
    c.run("Lender metadata", [*rustc, "--crate-name", "provider", "--emit=metadata", str(ROOT / "lib.rs")])
    mir = [*rustc, "-Zunpretty=mir", "lib.rs"]
    private = c.run("Unwind wrapper", mir, cwd=ROOT)
    field.check_mir(ROOT, private, mir, ("lend_field", "lend", "apply"))

    Path("provider.rsspec").write_text(interface())
    source = (HERE / "unwind_client.rs").read_text()
    path = Path("client.rs")
    path.write_text(source)
    link = "provider=libprovider.rmeta"
    c.run("Guarded caller MIR", [*rustc, "--extern", link, "--emit=mir", str(path)])
    check_mir(Path("client.mir").read_text())
    command = [tool, "-verbose", "1", "-extern_spec", "provider=provider.rsspec",
               "-rustc_args", c.UNWIND_ARGS + " --extern " + link, str(path)]
    log = c.run("Guarded caller", command)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    for name, count in (("handle", 6), ("scope", 6), ("run", 2)):
        c.check_body(log, name, safe=name == "run")
        events = log.split(f"Verifying function '{name}'", 1)[1].split("Verifying function '", 1)[0]
        c.require(events.count("Executing return statement") == count, "Review exits in " + name)
    print("Checked the safe caller, temporary header, input cleanup and both allocator loan exits")
    print(log.strip().splitlines()[-1])
    mutations(source, path, command)


def mutations(source, path, command):
    handle = "Verifying function 'handle'"
    run = "Function 'run': Function prototype implementation check"

    def reject(label, code, context, expected):
        path.write_text(code)
        log = c.run(label, command, negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        c.require(expected in error and f": note: {context}" in log, log[-3000:])
        print(error)

    bound = "    lifetime_inclusion('a, lft_of_type::<A>()) == true &*&\n"
    reject("No bound on handle", change(source, bound, ""), handle,
           "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))")
    reject("Oversized loan", change(source, "let_lft 'a = func_lft;", "let_lft 'a = 'b;"),
           "Verifying function 'scope'", "Cannot prove lifetime_inclusion(lft_of(typeid_of_lft(lft_of('b_typeid))), lft_of_type(A_typeid))")
    shield = "let mut shield = ManuallyDrop::new(w);"
    bare = change(change(source, shield, "let mut shield = w;"), "&mut *shield", "&mut shield")
    reject("No unwind guard", bare, handle, "No matching heap chunks: own(provider::vec::Vec_type_info(")
    early = shield + "\n    //@ assert provider::vec::ready(currentThread, x, v, id, p, cap, n, xs, spare);"
    reject("Overlapping owner", change(source, shield, early), handle,
           "No matching heap chunks: provider::vec::ready<T, A>(currentThread, x,")
    reject("Wrong replacement", change(source, "pair.value, pair.replacement)", "pair.replacement, pair.value)"),
           handle, "after = cons(some(get_Inputs_replacement(inputs)), tail(spare))")
    resume = "    provider::vec::resume(_t, view.ptr);"
    before_end = "    open_lifetime_intersection_token(_q_x/2, 'x, long);"
    reject("Early recovery", change(source, before_end, before_end + "\n" + resume), run,
           "No matching heap chunks: [_]lifetime_dead_token(lifetime_intersection(lft_of('x_typeid), long))")
    reject("No recovery", change(source, resume, ""), run,
           "No matching heap chunks: provider::vec::ready<T, A>(_t, get_Access_ptr(view),")
    bits = "assert now == bits || size < capacity && now == cons(some(replacement), tail(bits));"
    reject("Stale spare bits", change(source, bits, "assert now == bits;"), run, "Cannot prove after = spare.")
    path.write_text(source)
