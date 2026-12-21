"""Prove a safe forwarder and check the caller that lends both lifetime tokens."""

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
from repros import closed as cl
from repros.modular import clause

HERE = Path(__file__).resolve().parent
TOOL = str(cl.BIN / "verifast")


# Leave the exact token fraction in the closed borrow. Split it in the
# body of push, where it supplies the bound for the full receiver lifetime.
def guard(code):
    base = section(code, "lem split_receiver<T, A>", "\n}")
    pack = change(base, "split_receiver", "pack_receiver")
    pack = change(
        pack,
        "full_borrow(k, slot::contents::<T, A>(t, x)) &*& [f]lifetime_token(k) &*&\n        lifetime_inclusion(k, lft_of_type::<A>()) == true;",
        """[f]lifetime_token(k) &*& exists::<real>(?amount) &*&
        full_borrow(k, sep(slot::contents::<T, A>(t, x), lifetime_token_(amount, lft_of_type::<A>())));""",
    )
    pack = change(pack, "split_allocator_loan::<A>(k, ordinary, part);", "close exists(part);")
    return change(code, base, pack)


def target(code):
    code = cl.project_methods(code, "scoped")
    code = guard(code)
    base = cl.method(code, c.PUSH)
    f = change(
        base,
        "[?frac]lifetime_token(?loan) &*& full_borrow(loan, slot::contents::<T, A>(currentThread, self));",
        """[?frac]lifetime_token('a) &*& exists::<real>(?part) &*&
        full_borrow('a, sep(slot::contents::<T, A>(currentThread, self), lifetime_token_(part, lft_of_type::<A>())));""",
    )
    f = change(
        f,
        "held::<T, A>(loan, currentThread, slot)",
        "full_borrow(loan, <T>.full_borrow_content(currentThread, slot))",
    )
    f = change(f, "split_receiver::<T, A>", "pack_receiver::<T, A>")
    f = change(f, "                        grant::<T, A>('a, 'a, _t, ptr);\n", "")
    f = change(
        f,
        "        //@ open_full_borrow_strong_(loan,",
        """        //@ open exists(part);
        //@ split_allocator_loan::<A>(loan, slot::contents::<T, A>(currentThread, self), part);
        //@ open_full_borrow_strong_(loan,""",
    )
    f = change(
        f,
        "        //@ close held::<T, A>(loan, currentThread, end);",
        """        //@ close held::<T, A>(loan, currentThread, end);
        //@ grant::<T, A>(loan, loan, currentThread, end);""",
    )
    f = re.sub(r"\bloan\b", "'a", f)
    c.require(
        cl.GHOST.sub("", base).split() == cl.GHOST.sub("", f).split(), "Changed executable Rust in push"
    )
    return change(code, base, f)


def forward(code):
    push = cl.method(code, c.PUSH)
    contract = section(push, "    /*@\n    req", "    }\n    @*/")
    contract = (
        contract.replace("self", "x")
        .replace("slot::contents", "contents")
        .replace("struct_Vec_padding", "vec::struct_Vec_padding")
    )
    for n in ("pack_receiver", "unwind_push"):
        contract = contract.replace(n, "vec::" + n)

    return contract


# Reuse the two header states. Push unwinds while both loans are
# outstanding. Pop unwinds after the original fractions have returned.
def runner():
    before = cl.caller(False)
    failure = section(before, "Vec::<T, A>(currentThread, ?before", "    };")
    failure = change(
        failure,
        section(failure, "        end_reborrow_token(", "\n    } else {"),
        """        [1/2]lifetime_token(?k) &*& borrow_end_token(k, lifetime_token_(q, 'a)) &*&
        lifetime_inclusion(k, 'a) == true &*&
        borrow_end_token(k, sep(contents::<T, A>(currentThread, x), lifetime_token_(part, lft_of_type::<A>()))) &*&
        close_full_borrow_token_strong_(k, contents::<T, A>(currentThread, x), 1/2)
    } else {""",
    )
    failure = change(
        failure,
        "close_full_borrow_token(contents::<T, A>(currentThread, x), q, 'a)",
        "[q]lifetime_token('a) &*& [part]lifetime_token(lft_of_type::<A>())",
    )
    src = (HERE / "forward.rs").read_text()
    contents = section(before, "pred_ctor contents<T, A>", ";")
    src = change(src, "CONTENTS", contents)
    src = change(
        change(src, "    UNWIND", "    " + failure),
        "FAILURE",
        failure.replace("currentThread", "t").replace("'a", "parent"),
    )

    # Keep the exported ordinary predicate identical to the unguarded
    # ownership definition. enter and repay prove the pack/unpack steps.
    vector = (c.HERE / "verified" / cl.VEC).read_text()
    ordinary = section(vector, "pred<T, A> <Vec<T, A>>.own(t, v) =", ";").split("=\n    ", 1)[1]
    src = change(src, "ORDINARY", ordinary)
    spec = src.split("pub fn run")[1]
    for name, key in (("PRE", "req"), ("POST", "ens"), ("UNWIND", "on_unwind_ens")):
        exp = clause(spec, key).replace("currentThread", "t")
        if key == "req":
            exp = change(exp, "thread_token(?t) &*& t == t", "thread_token(t)").removesuffix(";")
        src = change(src, "INTERNAL_" + name, re.sub(r"\bresult\b", "out", exp))
    return src


def stage():
    c.fixed_parameters("verified", "base", clients=False)
    c.add_guard("base", "guarded_input", c.BOUND)
    root = Path("provider")
    shutil.copytree("guarded_input", root)
    for n in ("round_trip", "reborrow"):
        (root / (n + ".rs")).unlink()
    lib = root / "lib.rs"
    header = change(change(lib.read_text(), "mod round_trip;", "mod slot;"), "mod reborrow;", "")
    for n in ("returned", "slot"):
        header = change(header, f"mod {n};", f'#[unstable(feature = "proofs", issue = "none")]\npub mod {n};')
    lib.write_text(header)
    path = root / cl.VEC
    code = target(path.read_text())
    path.write_text(code)
    (root / "slot.rs").write_text(change(runner(), "// CONTRACT", forward(code)))
    c.audit_assumptions(root)

    # Compile the same Rust clients against the unannotated production
    # declarations and functions with neither the marker nor the contracts.
    shutil.copytree(root, "production")
    for module in c.MODULES:
        shutil.copyfile(Path("original", module), Path("production", module))
    for panic in ("abort", "unwind"):
        tree = "forward_" + panic
        shutil.copytree(root, tree)
        if panic == "abort":
            c.abort_outcomes(tree, ("slot.rs", 2), (cl.VEC, 4), ("raw_vec/mod.rs", 3))
        else:
            c.import_constant(tree)
        c.audit_assumptions(tree)


# Derive the external sides of the three entailments after successful
# verification. Keep the provider's guarded ownership private.
def interface(tree):
    text = Path(tree, "slot.rs").read_text()
    ordinary = section(text, "pred ordinary<T, A>", ") =").removesuffix(" =")
    ordinary = change(ordinary, "v: Vec", "v: vec::Vec")
    run = section(text, "pub fn run", "-> Answer<T>")
    run = change(run, "pub fn run<'a, T, A: Allocator>", "fn run<T, A, 'a>")
    run = change(run, "&'a mut Vec", "&'a mut vec::Vec")

    def exported(name, key):
        lem = section(text, "lem " + name + "<", "\n{")
        term = re.sub(r"\bt\b", "currentThread", clause(lem, key))
        return re.sub(r"\bout\b", "result", term)

    spec = f"""mod vec {{ struct Vec<T, A>; }}
mod slot {{
    struct Answer<T>;
    //@ {ordinary};
    {run};
    /*@
    req {exported("enter","req")}
    @*/
    /*@
    ens {exported("success","ens")}
    @*/
    /*@
    on_unwind_ens {exported("failure","ens")}
    @*/
}}
"""
    return re.sub(r"\b(slot|vec)::", r"provider::\1::", spec)


def consumer():
    # Only the ownership of the answer is exported here. The exact
    # value check stays in the main runner. Reuse the same Rust caller.
    src = (
        (cl.HERE / "storage_client.rs")
        .read_text()
        .replace("provider::vec::ordinary", "provider::slot::ordinary")
    )
    src = src.replace("round_trip::", "slot::").replace("provider::slot::through", "provider::slot::run")
    src = src.replace("provider's direct", "provider's scoped")
    for args in ("value, replacement", "value, replacement", "c, d"):
        term = f" &*&\n    result == provider::slot::answer({args});"
        c.require(term in src, "Review the external answer")
        src = src.replace(term, ";", 1)
    return change(src, "    //@ assert first == provider::slot::answer(a, b);\n", "")


def compare(panic):
    tree = "forward_" + panic
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    actual = cl.rustc(tree, args)
    baseline = cl.rustc("production", args)
    for fn in ("slot::forward", "run"):
        name = "fn " + fn + "("
        body = section(actual, name, "\n}")
        c.require(body == section(baseline, name, "\n}"), "Client MIR changed for " + fn)
        if fn == "slot::forward":
            c.require(body.count("::push_within_capacity(") == 1 and "-> Result<&mut T, T>" in body, body)
        else:
            for op, count in (
                ("slot::forward::<T, A>(", 1),
                ("core::mem::replace::<T>(", 1),
                ("::pop(", 1),
                ("::take(", 3),
                ("::unwrap(", 2),
            ):
                c.require(body.count(op) == count, "Review " + op)
            if panic == "unwind":
                c.require(len(re.findall(r"\(cleanup\): \{\s*drop\(", body)) == 5, "Review cleanup drops")
    # guarded_input has the same location of every impl as the test tree.
    c.require(c.mir(tree, args) == c.mir("guarded_input", args), "Selected method MIR differs")
    print("Both clients match production and all eleven methods match the scoped input in", panic)


def verify(panic):
    tree = "forward_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [TOOL, "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run("Proof " + tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + name, safe=True)
    for name in ("slot::forward", "slot::run"):
        c.check_body(log, name, safe=True)
    for name in (
        "slot::enter",
        "slot::success",
        "slot::failure",
        "slot::finish",
        "slot::recover",
        "slot::repay",
        "vec::pack_receiver",
        "vec::defer_slot",
        "vec::grant",
        "vec::split_allocator_loan",
        "vec::unwind_push",
        "vec::unwind_pop",
    ):
        c.check_body(log, name, safe=False)
    print(tree, "checked both public prototypes and bodies, accessors, callers and recovery")
    print(log.strip().splitlines()[-1])


def client():
    header = Path("provider.rsspec")
    spec = interface("forward_unwind")
    header.write_text(spec)
    caller = consumer()
    c.require(not re.search(r"\bassume(?:_correct)?\b", caller + spec), "Review consumer assumptions")
    Path("client.rs").write_text(caller)
    rustc = ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib"]
    c.run(
        "Provider metadata", [*rustc, "--crate-name", "provider", "--emit=metadata", "forward_unwind/lib.rs"]
    )
    link = "provider=libprovider.rmeta"
    c.run("Caller MIR", [*rustc, "--extern", link, "--emit=mir", "client.rs"])
    body = section(Path("client.mir").read_text(), "fn again(", "\n}")
    (first,) = re.findall(r"debug first => (_\d+);", body)
    c.require(
        body.count("borrowed::<T, A>(") == 2
        and body.count(f"drop({first})") == 2
        and re.search(rf"\(cleanup\): \{{\s*drop\({first}\)", body),
        "Expected two uses and both drops",
    )

    cmd = [
        TOOL,
        "-verbose",
        "1",
        "-extern_spec",
        "provider=provider.rsspec",
        "-rustc_args",
        c.UNWIND_ARGS + " --extern " + link,
        "client.rs",
    ]
    log = c.run("Repeated borrow with unwind", cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    c.check_body(log, "Access_own_mono", safe=True)
    for name, count in (("run", 2), ("borrowed", 2), ("again", 8)):
        c.check_body(log, name, safe=name == "run")
        trace = log.partition(f"Verifying function '{name}'")[2].split("Verifying function '", 1)[0]
        c.require(trace.count("Executing return statement") == count, "Review exits of " + name)
    print(log.strip().splitlines()[-1])

    ordinary = " &*& ordinary(currentThread, after)"
    missing = "No matching heap chunks: provider::slot::ordinary<T, A>"
    for label, old, new, diagnostic, location in (
        (
            "Lost call token on unwind",
            "on_unwind_ens [1/2]lifetime_token(call) &*&",
            "on_unwind_ens",
            "No matching heap chunks: lifetime_token(func_lft)",
            "fn run<'a",
        ),
        (
            "Lost call token on return",
            "ens [1/2]lifetime_token(call) &*& thread_token(currentThread) &*& *x |-> ?after &*& ordinary(currentThread, after) &*&",
            "ens thread_token(currentThread) &*& *x |-> ?after &*& ordinary(currentThread, after) &*&",
            "No matching heap chunks: lifetime_token(func_lft)",
            "fn run<'a",
        ),
        (
            "Lost storage on return",
            ordinary + " &*&",
            " &*&",
            missing,
            "ens thread_token(currentThread) &*& *view.ptr |-> ?w",
        ),
        ("Lost storage on unwind", ordinary + ";", ";", missing, "on_unwind_ens thread_token(currentThread)"),
    ):
        header.write_text(change(spec, old, new))
        reject(label, cmd, "run", diagnostic, location)
    header.write_text(spec)


def reject(label, cmd, fn, diagnostic, location):
    log = c.run(label, cmd, negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require(
        diagnostic in error and location in log and f": note: Verifying function '{fn}'" in log, log[-3000:]
    )
    print(error)


def controls():
    push = c.VEC + c.PUSH
    split = "split_allocator_loan::<A>('a, slot::contents::<T, A>(currentThread, self), part);"
    cell = "open_full_borrow_content(t, slot);"
    forward_call = "x.push_within_capacity/*@::<T, A, 'a>@*/(value)"
    # Keep the actual split and the fractional loan. Omit only the
    # inference that the receiver lifetime fits in the allocator lifetime.
    yield (
        "no_inclusion",
        cl.VEC,
        split,
        """full_borrow_split('a, slot::contents::<T, A>(currentThread, self), lifetime_token_(part, lft_of_type::<A>()));
        //@ full_borrow_into_frac('a, lifetime_token_(part, lft_of_type::<A>()));""",
        push,
        "Cannot prove sizeof(T_typeid) = 0 || lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))",
        "grant::<T, A>('a, 'a, currentThread, end);",
    )
    missing = "No matching heap chunks: "
    yield (
        "no_grant",
        cl.VEC,
        "grant::<T, A>('a, 'a, currentThread, end);",
        "assert true;",
        push,
        missing + "full_borrow(lft_of('a_typeid)",
        "Result::Ok(slot) => full_borrow('a,",
    )
    yield (
        "wrong_amount",
        cl.VEC,
        "close exists(part);",
        "close exists(part / 2);",
        "vec::pack_receiver",
        "lifetime_token_((guard_fraction * 1/2),",
        "lifetime_token_(amount,",
    )
    yield (
        "overlong",
        "slot.rs",
        forward_call,
        forward_call.replace("'a", "'static"),
        "slot::forward",
        missing + "[_]lifetime_token(lft_of('static_typeid))",
        "x.push_within_capacity/*@::<T, A, 'static>",
    )
    yield (
        "no_parent",
        "slot.rs",
        "frac_borrow_lft_incl(k, q, 'a);",
        "assert true;",
        "slot::run",
        "Cannot prove lifetime_inclusion(k, lft_of('a_typeid))",
        "assert lifetime_inclusion(k, 'a)",
    )
    yield (
        "early_parent",
        "slot.rs",
        cell,
        cell + "\n                //@ assert *x |-> _;",
        "slot::run",
        missing + "points_to_<vec::Vec<T, A>>",
        "assert *x |-> _;",
    )
    yield (
        "early_end",
        "slot.rs",
        cell,
        cell + "\n                //@ end_lifetime(k);",
        "slot::run",
        missing + "lifetime_token(k)",
        "//@ end_lifetime(k);",
    )
    yield (
        "no_death",
        "slot.rs",
        "end_lifetime(k);",
        "",
        "slot::finish",
        missing + "[_]lifetime_dead_token(k)",
        "borrow_end(k, lifetime_token_(q, parent));",
    )
    yield (
        "wrong_guard",
        "slot.rs",
        "close exists(part);",
        "close exists(part/2);",
        "slot::run",
        "lifetime_token_((part * 1/2),",
        "match forward/*@::<T, A, 'child>",
    )
    yield (
        "no_push_recovery",
        "slot.rs",
        "vec::unwind_push(t, x, k, 1/2);",
        "",
        "slot::recover",
        missing + "lifetime_token(k)",
        "finish(t, x, k, part, parent, q);",
    )
    yield (
        "no_parent_return",
        "slot.rs",
        "borrow_end(k, lifetime_token_(q, parent));",
        "",
        "slot::finish",
        missing + "[_]lifetime_token_(q, parent)()",
        "open lifetime_token_(q, parent)();",
    )
    yield (
        "no_repayment",
        "slot.rs",
        "lifetime_token_trade_back(part, lft_of_type::<A>());",
        "",
        "slot::repay",
        missing + "[1/2]lifetime_token(call)",
        "ens [1/2]lifetime_token(call)",
    )
    yield (
        "no_recovery",
        "slot.rs",
        "recover(t, x, part, 'a, q);",
        "",
        "slot::failure",
        missing + "[q]lifetime_token(lft_of('a_typeid))",
        "repay(t, x, call, 'a, q, part);",
    )
    yield (
        "no_pop_recovery",
        "slot.rs",
        "vec::unwind_pop(t, x);",
        "",
        "slot::recover",
        missing + "slot::contents(",
        "ens [q]lifetime_token(parent)",
    )


def mutation(case):
    label, path, old, new, fn, diagnostic, location = case
    c.mutate_ghost("forward_unwind", label, path, (old, new))
    c.audit_assumptions(label)
    reject(label, [TOOL, "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"], fn, diagnostic, location)


def check():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    c.prepare()
    stage()
    print("Both forwarder proofs and the consumer run without -allow_assume.")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        # Check the scalar helper before importing it in the unwind proof.
        for mode in ("abort", "unwind"):
            comparison = pool.submit(compare, mode)
            verify(mode)
            comparison.result()
        refinements = [pool.submit(cl.refine, ("forward", mode)) for mode in ("abort", "unwind")]
        client()
        list(pool.map(mutation, controls()))
        for task in refinements:
            task.result()


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-forward-") as work:
        os.chdir(work)
        check()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print("Forwarder passed in both modes, both refinements passed, repeated caller and 18 controls checked.")
    print(f"Elapsed {time.monotonic()-start:.1f}s, maximum child RSS {rss} KiB on Linux")
