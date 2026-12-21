"""Check an ordinary client, an escaping reference and recovery in one crate."""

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
from repros import forward as fw

HERE = Path(__file__).resolve().parent
MODES = ("scoped", "independent", "view")


# The loan covers the vector. The actual Rust lifetime 'a governs access
# to the result. Prove the conversion inside push, before forwarding.
def target(code):
    code = cl.project_methods(code, "scoped")
    push = cl.method(code, c.PUSH)
    f = change(
        push,
        "full_borrow(loan, slot::contents::<T, A>(currentThread, self));",
        """full_borrow(loan, slot::contents::<T, A>(currentThread, self)) &*&
        lifetime_inclusion('a, loan) == true &*&
        (std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, lft_of_type::<A>())) == true;""",
    )
    f = change(
        f,
        "held::<T, A>(loan, currentThread, slot)",
        "full_borrow('a, <T>.full_borrow_content(currentThread, slot))",
    )
    f = change(f, "                        grant::<T, A>('a, 'a, _t, ptr);\n", "")
    f = change(
        f,
        "        //@ close held::<T, A>(loan, currentThread, end);",
        """        //@ close held::<T, A>(loan, currentThread, end);
        //@ grant::<T, A>(loan, 'a, currentThread, end);""",
    )
    c.require(
        cl.GHOST.sub("", push).split() == cl.GHOST.sub("", f).split(), "Changed executable Rust in push"
    )
    return change(code, push, f)


# As in deferred.py, use a named Rust lifetime on the adapter. A Loan
# with a block-local lifetime directly in the argument fails translation.
def for_view(client):
    exchange = section(client, "fn exchange", "output.take().unwrap()\n}")
    header, body = exchange.split("safety_proof {")
    bridge = (
        change(header.removesuffix("/*@\n"), "fn exchange", "unsafe fn pass_child")
        + """{
    let child = Loan { ptr: x, _t: PhantomData, _a: PhantomData };
    exchange/*@::<T, A, 'a>@*/(child, value, replacement)
}
"""
    )
    header = change(header, "x: &'a mut Vec<T, A>", "view: Loan<'a, T, A>")
    header = re.sub(r"\bx\b", "view.ptr", header)
    body = change(
        body,
        "vec::split_receiver::<T, A>('a, _t, x);",
        "open <Loan<'a, T, A>>.own(_t, view);\n    let x = view.ptr;",
    )
    body = change(
        body, "    let mut input = Some(value);", "    let x = view.ptr;\n    let mut input = Some(value);"
    )
    client = change(client, exchange, header + "safety_proof {" + body)
    op = "exchange/*@::<T, A, 'child>@*/(x, values.original, values.popped)"
    client = change(client, op, "unsafe { " + op.replace("exchange", "pass_child") + " }")
    return change(client, "x.pop()", "unsafe { x.vf_pop() }") + "\n" + bridge


def module(code, mode):
    independent = mode == "independent"
    client = cl.caller(True) if independent else cl.view_client()
    pre = client[client.index("use crate::alloc") : client.index("fn use_plain")]
    run = section(client, "fn use_plain", "}\n@*/")
    pre = change(
        pre, "//@ use std::option::Option;", "//@ use std::option::Option;\n//@ use std::result::Result;"
    )
    contract = change(fw.forward(code), "split_receiver::<T, A>", "vec::split_receiver::<T, A>")
    forward = section((cl.HERE / "forward.rs").read_text(), "fn forward", "\n}")
    failure = (
        section(contract, "on_unwind_ens", ";")
        .replace("loan, contents", "'a, contents")
        .replace(", frac)", ", q)")
    )
    src = (HERE / "local.rs").read_text()
    src = change(src, "FAILURE", failure)
    src = change(src, "// BODY", run)
    if mode != "scoped":
        # Keep the caller safe. The two private functions have explicit
        # preconditions. Neither uses an ordinary public push prototype.
        contract = change(contract, section(contract, "    /*@\n    safety_proof", "    @*/"), "")
        op = "x.push_within_capacity/*@::<T, A, 'a>@*/(value)"
        forward = "unsafe " + change(forward, op, "unsafe { " + op.replace("x.", "x.vf_") + " }")
        op = "forward/*@::<T, A, 'access>@*/(x, input.take().unwrap())"
        src = change(src, op, "unsafe { " + op + " }")
    if independent:
        src = change(src, "vec::split_receiver", "vec::ordinary_receiver")
        src = change(src, "    let x = view.ptr;\n", "")
    src = pre + change(forward, "// CONTRACT", contract) + "\n\n" + src
    if mode == "view":
        src = for_view(src)
    # Naming the child's lifetime reserves half of q in use_plain. Only
    # the remaining half is needed to open the vector inside exchange.
    for t, x in (("t", "x"), ("currentThread", "x" if independent else "view.ptr")):
        token = f"close_full_borrow_token_strong_(k, contents::<T, A>({t}, {x}), q)"
        src = change(src, token, "[q/2]lifetime_token(k) &*&\n        " + token.replace(", q)", ", q/2)"))
    return change(src, "vec::unwind_push(t, x, k, q);", "vec::unwind_push(t, x, k, q/2);")


def build(mode):
    root = Path(mode)
    if mode == "view":
        # Project the two new contracts onto the original covariant
        # declarations. Only the temporary copy of verified is edited.
        source = Path("verified", cl.VEC)
        before = source.read_text()
        code = target(before)
        code = change(code, section(code, "lem split_receiver<T, A>", "\n}"), "")
        try:
            source.write_text(code)
            c.project("verified", mode, c.SELECTED)
        finally:
            source.write_text(before)
        c.add_client_result(mode)
        with (root / "lib.rs").open("a") as out:
            out.write("\nmod slot;\n")
        (root / "slot.rs").write_text(module(code, mode))
        return
    shutil.copytree("base" if mode == "independent" else "guarded_input", root)
    for n in ("round_trip", "reborrow"):
        (root / (n + ".rs")).unlink()
    lib = root / "lib.rs"
    lib.write_text(change(change(lib.read_text(), "mod round_trip;", "mod slot;"), "mod reborrow;", ""))
    path = root / cl.VEC
    code = target(path.read_text())
    client = module(code, mode)
    if mode == "independent":
        lemma = section((cl.HERE / "closed_lemmas.rs").read_text(), "lem ordinary_receiver<T, A>", "\n}")
        code = change(code, section(code, "lem split_receiver<T, A>", "\n}"), lemma)
        code = cl.private_push(code, True)
    path.write_text(code)
    (root / "slot.rs").write_text(client)


def stage():
    c.prepare()
    c.fixed_parameters("verified", "base", clients=False)
    c.add_guard("base", "guarded_input", c.BOUND)
    for mode in MODES:
        build(mode)
        c.audit_assumptions(mode)
        private = mode != "scoped"
        # Compile these clients on the production types and public methods.
        reference = Path(mode + "_production")
        shutil.copytree(mode, reference)
        for file in c.MODULES:
            shutil.copyfile(Path("original", file), reference / file)
        if private:
            path = reference / "slot.rs"
            text = change(path.read_text(), "unsafe fn forward", "fn forward")
            text = change(
                text,
                "unsafe { x.vf_push_within_capacity/*@::<T, A, 'a>@*/(value) }",
                "x.push_within_capacity/*@::<T, A, 'a>@*/(value)",
            )
            call = "forward/*@::<T, A, 'access>@*/(x, input.take().unwrap())"
            text = change(text, "unsafe { " + call + " }", call)
            if mode == "view":
                text = change(text, "unsafe { x.vf_pop() }", "x.pop()")
                text = change(text, "unsafe fn pass_child", "fn pass_child")
                op = "pass_child/*@::<T, A, 'child>@*/(x, values.original, values.popped)"
                text = change(text, "unsafe { " + op + " }", op)
            path.write_text(text)
        for panic in ("abort", "unwind"):
            tree = mode + "_" + panic
            shutil.copytree(mode, tree)
            if panic == "abort":
                modules = [] if mode == "view" else [(cl.VEC, 3 if private else 4), ("raw_vec/mod.rs", 3)]
                c.abort_outcomes(tree, ("slot.rs", 2 if private else 3), *modules)
            else:
                c.import_constant(tree)
            c.audit_assumptions(tree)


def verify(case):
    mode, panic = case
    private = mode != "scoped"
    tree = mode + "_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [fw.TOOL, "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run("Proof " + tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            copied = mode == "view" or private and name == c.PUSH
            c.check_body(log, prefix + ("vf_" if copied else "") + name, safe=not copied)
    c.check_body(log, "slot::forward", safe=not private)
    for name in ("exchange", "use_plain"):
        c.check_body(log, "slot::" + name, safe=True)
    if mode != "independent":
        c.check_body(log, "slot::from_borrow", safe=False)
        for name in ("Loan_send", "Loan_own_mono"):
            c.check_body(log, "slot::" + name, safe=True)
    for fn in (
        "slot::end_child",
        "slot::recover",
        "vec::defer_slot",
        "vec::close_receiver",
        "vec::grant",
        "vec::unwind_push",
        "vec::unwind_pop",
    ):
        c.check_body(log, fn, safe=False)
    adapter = {
        "scoped": "vec::split_receiver",
        "independent": "vec::ordinary_receiver",
        "view": "slot::pass_child",
    }
    c.check_body(log, adapter[mode], safe=False)
    print(tree, "verified both bodies, accessors, forwarder, safe callers and recovery")
    print(tree, log.strip().splitlines()[-1])


def compare(case):
    mode, panic = case
    tree = mode + "_" + panic
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    actual = cl.rustc(tree, args)
    baseline = cl.rustc(mode + "_production", args)
    c.check_constant(actual)
    callee = "pass_child" if mode == "view" else "exchange"
    clients = [
        ("slot::forward", ("::push_within_capacity(", "-> Result<&mut T, T>"), 0),
        ("exchange", ("slot::forward::<T, A>(", "core::mem::replace::<T>("), 3),
        ("use_plain", (callee + "::<T, A>(", "::pop("), 4),
    ]
    if mode == "view":
        clients.append(("pass_child", ("exchange::<T, A>(",), 0))
    for name, calls, drops in clients:
        head = "fn " + name + "("
        body = section(actual, head, "\n}")
        if mode != "scoped" and name == "slot::forward":
            body = change(body, "::vf_push_within_capacity(", "::push_within_capacity(")
        if mode == "view" and name == "use_plain":
            body = change(body, "::vf_pop(", "::pop(")
        c.require(body == section(baseline, head, "\n}"), tree + " changed MIR of " + name)
        for op in calls:
            c.require(body.count(op) == 1, "Review " + op)
        if panic == "unwind":
            c.require(
                len(re.findall(r"\(cleanup\): \{\s*drop\(", body)) == drops, "Review cleanup in " + name
            )
    if mode != "scoped":
        methods = (c.PUSH, c.POP) if mode == "view" else (c.PUSH,)
        for method in methods:
            pattern = r"^fn vec::<impl at [^\n]+>::(vf_)?" + method + r"\(_1: &mut Vec<.*?^}"
            public, private = [m[0] for m in re.finditer(pattern, actual, re.S | re.M)]
            c.require(public == private.replace("::vf_", "::"), "Private MIR changed for " + method)
    else:
        c.require(c.mir(tree, args) == c.mir("guarded_input", args), "Selected method MIR differs")
    print(tree, "matched production client MIR and checked target MIR")


def controls():
    push = c.VEC + c.PUSH
    grant = "grant::<T, A>(loan, 'a, currentThread, end);"
    whole = grant.replace("'a", "loan")
    shrink = "lifetime_inclusion('a, loan) == true &*&"
    bound = "(std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, lft_of_type::<A>())) == true;"
    needed = (
        "Cannot prove sizeof(T_typeid) = 0 || lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))"
    )
    missing = "No matching heap chunks: "
    yield ("whole", "scoped", cl.VEC, grant, whole, push, needed.replace("lft_of('a_typeid)", "loan"), whole)
    yield (
        "no_grant",
        "scoped",
        cl.VEC,
        grant,
        "assert true;",
        push,
        missing + "full_borrow(lft_of('a_typeid)",
        "Result::Ok(slot) => full_borrow('a,",
    )
    yield (
        "no_shrink",
        "scoped",
        cl.VEC,
        shrink,
        "",
        push,
        "Cannot prove lifetime_inclusion(lft_of('a_typeid), loan)",
        grant,
    )
    yield ("no_bound", "scoped", cl.VEC, bound, "true;", push, needed, grant)
    forward = "x.push_within_capacity/*@::<T, A, 'a>@*/(value)"
    longer = forward.replace("'a", "'static")
    yield (
        "overlong",
        "scoped",
        "slot.rs",
        forward,
        longer,
        "slot::forward",
        "Cannot prove lifetime_inclusion(lft_of('static_typeid), loan)",
        longer,
    )

    # No scoped receiver in these cases. Supplying the parent instead of
    # the local result lifetime asks for precisely the missing implication.
    call = "forward/*@::<T, A, 'access>@*/"
    exchange = "slot::exchange"
    cell = "open_full_borrow_content(t, slot);"
    yield (
        "parent",
        "independent",
        "slot.rs",
        call,
        call.replace("'access", "'a"),
        exchange,
        needed,
        call.replace("'access", "'a"),
    )
    yield (
        "early_parent",
        "independent",
        "slot.rs",
        cell,
        cell + "\n                //@ assert *x |-> _;",
        exchange,
        missing + "points_to_<vec::Vec<T, A>>(x, _)",
        "assert *x |-> _;",
    )
    yield (
        "early_end",
        "independent",
        "slot.rs",
        cell,
        cell + "\n                //@ end_lifetime(func_lft);",
        exchange,
        missing + "lifetime_token(func_lft)",
        "end_lifetime(func_lft);",
    )
    yield (
        "no_cell",
        "independent",
        "slot.rs",
        "close_full_borrow(cell);",
        "assert true;",
        exchange,
        missing + "full_borrow(func_lft,",
        "leak full_borrow(func_lft, cell);",
    )
    yield (
        "no_end",
        "independent",
        "slot.rs",
        "end_child('a, local, receiver, q);",
        "assert true;",
        "slot::use_plain",
        missing + "full_borrow(lft_of('a_typeid), receiver)",
        "open_full_borrow(q, 'a, receiver);",
    )
    cleanup = "vec::unwind_push(t, x, k, q/2);"
    recover = "slot::recover"
    yield (
        "whole_cleanup",
        "independent",
        "slot.rs",
        cleanup,
        cleanup.replace("q/2", "q"),
        recover,
        missing + "close_full_borrow_token_strong_(k,",
        cleanup.replace("q/2", "q"),
    )
    yield (
        "no_push_recovery",
        "independent",
        "slot.rs",
        cleanup,
        "",
        recover,
        missing + "[q]lifetime_token(lifetime_intersection(parent, local))",
        "end_child(parent, local, receiver, q);",
    )
    yield (
        "no_pop_recovery",
        "independent",
        "slot.rs",
        "vec::unwind_pop(t, x);",
        "",
        recover,
        missing + "slot::contents(",
        "close_full_borrow(receiver);",
    )

    # The adapter for the original covariant declarations also has to
    # pass a real borrow, with a matching lifetime token.
    op = "exchange/*@::<T, A, 'a>@*/(child, value, replacement)"
    yield (
        "child_static",
        "view",
        "slot.rs",
        op,
        op.replace("'a", "'static"),
        "slot::pass_child",
        missing + "[_]lifetime_token(lft_of('static_typeid))",
        op.replace("'a", "'static"),
    )
    yield (
        "discard_child",
        "view",
        "slot.rs",
        op,
        "//@ leak full_borrow('a, contents::<T, A>(t, x));\n    " + op,
        "slot::pass_child",
        missing + "full_borrow(lft_of('a_typeid), slot::contents(",
        op,
    )


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    print("All local checks run without -allow_assume. Only the scoped check uses the public push prototype.")
    cases = [(m, p) for m in MODES for p in ("abort", "unwind")]
    mutants = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, cases))
        for panic in ("abort", "unwind"):
            # First verify the scalar contract imported by the unwind runs.
            list(pool.map(verify, [(m, panic) for m in MODES]))
        list(pool.map(cl.refine, cases))
        list(pool.map(cl.reject, mutants))
    print(
        f"Single-crate checks passed. {len(cases)} proofs, {len(cases)} refinements and {len(mutants)} expected failures."
    )


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-local-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
