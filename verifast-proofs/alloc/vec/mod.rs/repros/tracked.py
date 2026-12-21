"""Check one slot loan shared by push and four safe clients."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import re
import resource
import shutil
import tempfile
import time

import check as c
import direct
from functional import GHOST
from indexed import change, section
from repros import closed

HERE = Path(__file__).resolve().parent
PROOFS = c.HERE / "repros"
VEC = closed.VEC
MODES = ("public", "independent", "view")
PANICS = ("abort", "unwind")


def project(code, public):
    old = closed.method(code, c.PUSH)
    before = section(old, "    ens thread_token", "    };\n    @*/")
    contract = """    ens thread_token(currentThread) &*& [fraction]lifetime_token(loan) &*&
        if n == cap {
            result == Result::Err(value) &*& <T>.own(currentThread, value) &*&
            [1/2]ghost_cell::<option<T>>(key, none)
        } else {
            n < cap &*& result == Result::Ok(p + n) &*&
            lifetime_inclusion(lft_of_type::<A>(), id.lft) == true &*&
            [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
            full_borrow(loan, tracked(currentThread, id.lft, p + n, key))
        };
    @*/"""
    new = change(old, before, contract)
    args = "currentThread, self, v, id, p, cap, n, xs, spare, "
    new = change(new, "<T>.own(currentThread, value);",
                 "<T>.own(currentThread, value) &*&\n        active(" + args + "?loan, ?fraction, ?key);")
    new = change(new, "    on_unwind_ens\n", "    on_unwind_ens\n        active(" + args + "loan, fraction, key) &*&\n")
    rules, proof = (HERE / "tracked.rs").read_text().split("// PUSH_PROTOTYPE\n")
    new = change(new, section(new, "    /*@\n    safety_proof", "    }\n    @*/"), proof.rstrip())
    err = "            return Err(value);"
    new = change(new, err, "            //@ cancel(currentThread, self);\n" + err)
    ok = "        Ok(unsafe { &mut *end })"
    new = change(new, ok, "        //@ Vec_inv();\n        //@ issue(currentThread, self);\n" + ok)
    c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed executable push")
    code = change(code, old, new)
    # Share the ZST-safe singleton join between both proofs. Only the
    # public prototype needs to turn its loan into a plain Rust reference.
    helpers = (PROOFS / "backing.rs").read_text().split("// Embed ordinary storage")[0]
    if public:
        own = section(code, "pred<T, A> <Vec<T, A>>.own(t, v) =", ";")
        code = change(code, own, own[:-1] + " &*&\n    backing::<T>(alloc_id.lft, capacity)();")
        old_loan = section(code, "lem lend_slot<T, A>", "\n}")
        code = change(code, section(code, "// Close an unchanged receiver", old_loan), "")
        # The parent has already been split into the vector and its support.
        helpers = change(helpers, "activate_slot", "grant")
        slot = "full_borrow_content_at_lft(storage, t, p)"
        support = "support::<T>(storage, cap, r, f)"
        helpers = change(helpers, f"full_borrow(k, sep({slot}, {support}))",
                         f"full_borrow(k, {slot}) &*& full_borrow(k, {support})")
        helpers = change(helpers, f"    full_borrow_split(k, {slot}, b);\n", "")
    else:
        helpers = section(helpers, "lem append_slot<T>", "\n}")
        rules = rules.split("// Forget the value")[0] + "@*/\n"
    return code + "\n/*@\n" + helpers + "\n@*/\n" + rules


def client():
    # Keep the existing Rust caller, pop contract and cleanup proof.
    # Start the loan before the call and accept only the tracked result.
    source = (c.HERE / "round_trip.rs").read_text()
    old = section(source, "// One half records", "lem take_prefix<T>")
    code = change(source, old, "lem take_prefix<T>")
    inputs = "    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);"
    code = change(code, inputs, """    vec::active(currentThread, x, v, id, p, cap, n, xs, spare, ?loan, 1, ?key) &*&
    borrow_end_token(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key)) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);""")
    code = change(code, "    if h == 1 {\n        header == x", """    if h == 1 {
        vec::active(currentThread, x, v, id, p, cap, n, xs, spare, loan, 1, key) &*&
        borrow_end_token(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key)) &*&
        header == x""")
    code = change(code, "    let outcome = call();", """    assert array_at_lft(aid0.lft, p0, n0, ?orig);
    assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0, ?free);
    let local = begin_lifetime();
    let tag = create_ghost_cell::<option<T>>(none);
    let state = vec::snapshot(t, x, init, aid0, p0, cap0, n0, orig, free, tag);
    close vec::snapshot::<T, A>(t, x, init, aid0, p0, cap0, n0, orig, free, tag)();
    borrow(local, state);
    vec::start(local, t, x, init, aid0, p0, cap0, n0, orig, free, tag);
    let outcome = call();""")
    code = change(code, "                vec::restore_header(x, 1, v0);", """                vec::restore_header(x, 1, v0);
                vec::cancel(t, x);
                end_lifetime(local);
                borrow_end(local, state);
                open vec::snapshot::<T, A>(t, x, init, aid0, p0, cap0, n0, orig, free, tag)();
                ghost_cell_leak::<option<T>>(tag);""")
    recover = """            //@ end_lifetime(loan);
            //@ borrow_end(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key));
            //@ open vec::snapshot::<T, A>(currentThread, x, v, id, p, cap, n, xs, spare, key)();
            //@ ghost_cell_leak::<option<T>>(key);
"""
    code = change(code, "            //@ assert n == cap;\n", "            //@ assert n == cap;\n" + recover)
    replace = section(code, "            //@ vec::Vec_inv();", "            //@ foreach_append(xs, [next]);")
    code = change(code, replace, """            //@ assert n < cap;
            //@ assert slot == p + n;
            //@ let cell = vec::tracked(t, id.lft, slot, key);
            //@ open_full_borrow(1/2, loan, cell);
            //@ open vec::tracked::<T>(t, id.lft, slot, key)();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(slot, q);
            //@ assert *slot |-> value;
            //@ let next = replacement;
            let original = core::mem::replace(slot, replacement);
            //@ close_points_to_at_lft(slot);
            //@ lifetime_token_trade_back(q, id.lft);
            //@ ghost_cell_mutate(key, some(next));
            //@ close vec::tracked::<T>(t, id.lft, slot, key)();
            //@ close_full_borrow(cell);
            //@ leak full_borrow(loan, cell);
""" + recover.rstrip() + """
            //@ assert array_at_lft(id.lft, p, n + 1, append(xs, [next]));
            //@ assert foreach(append(xs, [next]), own(t));""")
    def rust(txt):
        return re.sub(r"//[^\n]*", "", GHOST.sub("", txt)).split()
    c.require(rust(source) == rust(code), "Changed round trip")
    return code


def twice(code, name):
    """Reuse the very same loan after closing it with a different value."""
    fn = code[code.index("fn " + name + "<"):]
    fn = change(fn, "fn " + name + "<", "fn " + name + "_twice<")
    fn = change(fn, "replacement: T)", "replacement: T, final_value: T)")
    fn = change(fn, "-> Returned<T, Option<T>>", "-> Returned<Returned<T, T>, Option<T>>")
    fn = change(fn, "<T>.own(currentThread, replacement);",
                "<T>.own(currentThread, replacement) &*& <T>.own(currentThread, final_value);")
    fn = change(fn, "cons(some(replacement),", "cons(some(final_value),")
    fn = change(fn, "append(xs, [replacement])", "append(xs, [final_value])")
    fn = change(fn, "result.original == value &*& result.popped == Option::Some(replacement);",
                """<T>.own(currentThread, final_value) &*& result.original.original == value &*&
    result.original.popped == replacement &*& result.popped == Option::Some(final_value);""")
    fn = change(fn, "close <returned::Returned<T, std::option::Option<T>>>.own(t, pair);",
                """close <returned::Returned<T, T>>.own(t, pair.original);
            close <returned::Returned<returned::Returned<T, T>, std::option::Option<T>>>.own(t, pair);""")
    fn = change(fn, "Returned { original, popped: Some(replacement) }",
                "Returned { original: Returned { original, popped: replacement }, popped: Some(final_value) }")
    fn = change(fn, "Returned { original, popped }",
                "Returned { original: Returned { original, popped: middle }, popped }")
    cell = section(fn, "            //@ open_full_borrow(1/2, loan, cell);", "            //@ close_full_borrow(cell);")
    repeat = change(cell, "let original = core::mem::replace(slot, replacement);",
                    "let middle = core::mem::replace(slot, final_value);")
    repeat = change(repeat, "assert *slot |-> value;", "assert *slot |-> first;")
    repeat = change(repeat, "let next = replacement;", "let next = final_value;")
    return code + "\n" + change(fn, cell, cell.replace("next", "first") + "\n" + re.sub(r"\bq\b", "q2", repeat))


def view_client():
    code = client()
    view = direct.ordinary_view()
    view = change(view, section(view, "// The original lender", "\n}"), "")
    code = change(code, "//@ use vec::{Vec, Vec_full_borrow_content};",
                  "//@ use vec::Vec;\nuse core::marker::PhantomData;\n" + view)
    code = change(code, "pub(crate) fn round_trip", "fn use_view")
    code = change(code, "x: &'a mut Vec<T, A>, value", "view: Loan<'a, T, A>, value")
    spec = section(code, "/*@\nreq thread_token", "}\n@*/")
    code = change(code, spec, direct.view_proof(spec))
    return change(code, "    match x.push", "    let x = view.ptr;\n    match x.push")


def drop_client(name, view, copies):
    code = (HERE / ("slot_" + name + ".rs")).read_text()
    if view:
        code = change(code, "fn round_trip_" + name, "fn use_view_" + name)
        code = change(code, "x: &'a mut Vec<T, A>", "view: Loan<'a, T, A>")
        spec = section(code, "/*@\nreq exists(false)", "}\n@*/")
        code = change(code, spec, direct.view_proof(spec))
        code = change(code, "    match x.push", "    let x = view.ptr;\n    match x.push")
    for op in copies:
        call = "x." + op + ("(value)" if op == c.PUSH else "()")
        code = change(code, call, "unsafe { " + call.replace("x.", "x.vf_") + " }")
    return "\n" + code


def drop_clients(view, copies=()):
    return "".join(drop_client(name, view, copies) for name in ("drop", "many"))


COPIES = {"public": (), "independent": (c.PUSH,), "view": (c.POP, c.PUSH)}


def attach(tree, code):
    Path(tree, "slot.rs").write_text(code)
    with Path(tree, "lib.rs").open("a") as out:
        out.write("\nmod slot;\n")


def stage():
    print("Auditing the main proof source before replacing its push contract and prototype.")
    c.prepare()
    c.fixed_parameters("verified", "public", clients=False)
    root = Path("public")
    lib = root / "lib.rs"
    lib.write_text(change(lib.read_text(), "\nmod reborrow;", ""))
    (root / "reborrow.rs").unlink()

    # Also check the same clients on ordinary &mut Vec with no token
    # in ownership. Only push uses a private contract in this case.
    shutil.copytree(root, "independent")
    vec = root / VEC
    vec.write_text(project(vec.read_text(), True))
    (root / "round_trip.rs").write_text(twice(client(), "round_trip"))
    vec = Path("independent", VEC)
    vec.write_text(closed.private_push(project(vec.read_text(), False), True))
    body = change(client(), "x.push_within_capacity(value)", "unsafe { x.vf_push_within_capacity(value) }")
    Path("independent", "round_trip.rs").write_text(twice(body, "round_trip"))

    source = Path("verified", VEC)
    before = source.read_text()
    try:
        source.write_text(project(before, False))
        c.project("verified", "view", c.SELECTED)
    finally:
        source.write_text(before)
    c.add_client_result("view")
    body = change(view_client(), "x.push_within_capacity(value)", "unsafe { x.vf_push_within_capacity(value) }")
    attach("view", twice(change(body, "x.pop()", "unsafe { x.vf_pop() }"), "use_view"))
    for mode in MODES:
        file = "slot.rs" if mode == "view" else "round_trip.rs"
        with Path(mode, file).open("a") as out:
            out.write(drop_clients(mode == "view", COPIES[mode]))
        for panic in PANICS:
            tree = mode + "_" + panic
            shutil.copytree(mode, tree)
            if panic == "abort":
                if mode == "view":
                    c.abort_outcomes(tree, ("slot.rs", 4))
                else:
                    c.abort_outcomes(tree, (VEC, 4 if mode == "public" else 3), ("raw_vec/mod.rs", 3), ("round_trip.rs", 4))
            else:
                c.import_constant(tree)
            c.audit_assumptions(tree)


def verify(case):
    mode, panic = case
    tree = mode + "_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", "-verbose", "1"]
    log = c.run("Proof " + tree, [*cmd, *flags, tree + "/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])

    def returns(fn, abort, unwind):
        body = log.partition(f"Verifying function '{fn}'")[2].split("Verifying function '", 1)[0]
        count = body.count("Executing return statement")
        c.require(count == (abort if panic == "abort" else unwind), f"Review {fn} returns, found {count}")

    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)

    def target(name):
        private = mode == "view" or (mode == "independent" and name == c.PUSH)
        return "vf_" + name if private else name

    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + target(name), safe=target(name) == name)
    returns(c.VEC + target(c.PUSH), 4, 8)
    returns(c.VEC + target(c.POP), 4, 6)
    for rule in ("start", "cancel", "issue", "append_slot", "retire_last"):
        c.check_body(log, "vec::" + rule, safe=False)
    client_fn = "round_trip::round_trip"
    if mode == "public":
        for rule in ("grant", "forget_value", "lend_zst", "static_outlives"):
            c.check_body(log, "vec::" + rule, safe=False)
    elif mode == "view":
        client_fn = "slot::use_view"
        c.check_body(log, "slot::from_borrow", safe=False)
        for rule in ("Loan_send", "Loan_own_mono"):
            c.check_body(log, "slot::" + rule, safe=True)
    for suffix, abort, unwind in (("", 2, 6), ("_twice", 2, 10), ("_drop", 2, 15), ("_many", 5, 19)):
        c.check_body(log, client_fn + suffix, safe=True)
        returns(client_fn + suffix, abort, unwind)
    print(tree, "checked both targets, nine accessors, loan, recovery and four safe callers")
    print(tree, log.strip().splitlines()[-1])


def overlap(tree, args):
    # Test the original declarations and public calls with a conflicting
    # pop just before a later use of the reference in each caller.
    files = ("round_trip.rs", "slot.rs")
    uses = ("let middle = core::mem::replace(slot, final_value);",
            "pending = Some(core::mem::replace(slot, pending.take().unwrap()));")
    extra = "let _overlap = x.pop();"
    expected = set()
    for file in files:
        path = Path(tree, file)
        code = path.read_text()
        for use in uses:
            code = change(code, use, extra + "\n            " + use)
            expected.add((file, use))
        path.write_text(code)
    cmd = ["rustc", "+nightly-2026-09-25", *args.split(), "--crate-type=lib",
           "--error-format=json", "--emit=metadata", "lib.rs"]
    log = c.run("Live reference " + tree, cmd, cwd=tree, negative=True)
    errors = [obj for obj in map(json.loads, log.splitlines()) if obj.get("code") and obj["level"] == "error"]
    c.require(len(errors) == len(expected), "Review overlap errors in " + tree)
    for error in errors:
        spans = {(s["file_name"], s["is_primary"], s["text"][0]["text"].strip()) for s in error["spans"]}
        matches = {(file, use) for file, use in expected if (file, False, use) in spans}
        c.require(len(matches) == 1, "Missing later use of slot in " + tree)
        file, use = matches.pop()
        expected.remove((file, use))
        required = {(file, True, extra), (file, False, "match x.push_within_capacity(value) {")}
        c.require(error["code"]["code"] == "E0499" and required <= spans, "Unexpected overlap diagnostic in " + file)
    print(tree, "rustc rejected early pop in all four two-write and loop callers with E0499")


def loop_mir(body, panic):
    # Check the emitted loop, including the implicit drop of the empty
    # option at reassignment. The explicit drop is outside this loop.
    local = dict(re.findall(r"debug (\w+) => (_\d+);", body))
    left, pending = local["left"], local["pending"]
    head, = re.findall(rf"{left} = copy {local['count']};\s*goto -> (bb\d+);", body)
    jump = f"goto -> {head};"
    replace = f"core::mem::replace::<T>(copy {local['slot']},"
    decrement = f"SubWithOverflow(copy {left}, const 1_usize)"
    c.require(body.count(jump) == 2 and body.count("Option::<T>::take(") == 2 and
              body.count("core::mem::drop::<T>(") == 1 and
              body.index(head + ": {") < body.index("Option::<T>::take(") < body.index(replace)
              < body.index(f"drop({pending})") < body.index(decrement) < body.rindex(jump)
              < body.rindex("Option::<T>::take(") < body.index("core::mem::drop::<T>(") < body.index("::pop("),
              "Review loop, exchange and final drop")
    drops = re.findall(r"^\s*drop\((_\d+)\)", body, re.M)
    cleanup = [pending, local["replacement"]] if panic == "unwind" else []
    c.require(drops == [pending, *cleanup], "Review implicit drops in loop caller")
    if panic == "unwind":
        edge, = re.findall(r"core::mem::drop::<T>\(.*unwind: (bb\d+)\]", body)
        c.require(f"{edge} (cleanup): {{\n        drop({pending})" in body, "Review pending option cleanup")


def target_drops(code, panic, copies):
    # The pinned implicit Drop translation does not follow a second
    # outgoing edge. Check that the selected methods have no such edge
    # that continues the current computation after a destructor panic.
    for op in (c.POP, c.PUSH):
        for tag in (("", "vf_") if op in copies else ("",)):
            pattern = r"^fn vec::<impl at [^\n]+>::" + tag + op + r"\(_1: &mut Vec<.*?^}"
            body, = re.findall(pattern, code, re.S | re.M)
            c.check_drop_edges(op, body, unwind=panic == "unwind")


def compare(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    tree = "production_" + panic
    shutil.copytree("original", tree)
    c.add_client_result(tree)
    c.add_round_trip(tree)
    # Compare every client against the same Rust body calling the public methods.
    single = client()
    with Path(tree, "round_trip.rs").open("a") as out:
        out.write(twice(single, "round_trip").removeprefix(single))
        out.write(drop_clients(False))
    attach(tree, twice(view_client(), "use_view") + drop_clients(True))
    baseline = closed.rustc(tree, args)
    target_drops(baseline, panic, ())
    for mode in MODES:
        compiled = closed.rustc(mode + "_" + panic, args)
        c.check_constant(compiled)
        copies = COPIES[mode]
        target_drops(compiled, panic, copies)
        for op in copies:
            pattern = r"^fn vec::<impl at [^\n]+>::(?:vf_)?" + op + r"\(_1: &mut Vec<.*?^}"
            public, private = re.findall(pattern, compiled, re.S | re.M)
            c.require(public == private.replace("::vf_", "::"), "Changed private " + op)
        for suffix in ("", "_twice", "_drop", "_many"):
            fn = ("use_view" if mode == "view" else "round_trip") + suffix
            first = "fn " + fn + "("
            actual = section(compiled, first, "\n}")
            for op in copies:
                actual = change(actual, "::vf_" + op + "(", "::" + op + "(")
            c.require(actual == section(baseline, first, "\n}"), "Changed client MIR for " + fn)
            swaps = 2 if suffix in ("_twice", "_drop") else 1
            for op, count in (("::push_within_capacity(", 1), ("core::mem::replace::<T>(", swaps), ("::pop(", 1)):
                c.require(actual.count(op) == count, "Review " + op + " in " + fn)
            if suffix == "_many":
                loop_mir(actual, panic)
                continue
            if suffix == "_drop":
                swap = "core::mem::replace::<T>("
                destroy = "core::mem::drop::<T>("
                c.require(actual.count(destroy) == 1 and
                          actual.index(swap) < actual.index(destroy) < actual.rindex(swap) < actual.index("::pop("),
                          "Review explicit drop order in " + fn)
                if panic == "unwind":
                    cleanup, = re.findall(r"core::mem::drop::<T>\(.*unwind: (bb\d+)\]", actual)
                    c.require(cleanup + " (cleanup)" in actual, "Missing explicit drop cleanup")
            if panic == "unwind":
                drops = re.findall(r"\(cleanup\): \{\s*drop\((_\d+)\)", actual)
                names = ["middle", "original", "final_value", "replacement"] if suffix else ["original", "replacement"]
                if suffix == "_drop":
                    names = ["saved", "displaced", "final_value", "replacement"]
                c.require(len(drops) == len(names) and all(f"debug {n} => {v};" in actual for n, v in zip(names, drops)),
                          "Review cleanup drops in " + fn)
    print("Four callers match the public calls and both private targets match the originals in", panic)
    overlap(tree, args)


def controls():
    push = c.VEC + c.PUSH
    issue = "issue(currentThread, self);"
    missing = "No matching heap chunks: "
    header = missing + "points_to_<vec::Vec<T, A>>"
    token = missing + "[fraction]lifetime_token(loan)"
    for label, check, diagnostic in (
        ("header", "assert *self |-> _;", header),
        ("prefix", "assert array_at_lft(id.lft, p, n, xs);", missing + "array_at_lft<T>"),
        ("element", "assert <T>.own(currentThread, _);", missing + "own(T_typeid)"),
        ("slot", "assert points_to_at_lft(id.lft, p + n, _);", missing + "points_to_at_lft<T>"),
    ):
        yield label, "public", VEC, issue, issue + "\n        //@ " + check, push, diagnostic, check
    yield ("full", "public", VEC, "cancel(currentThread, self);", "assert true;", push, token,
           "[fraction]lifetime_token(loan)")
    yield ("no_issue", "view", VEC, issue, "assert true;", c.VEC + "vf_" + c.PUSH, token,
           "[fraction]lifetime_token(loan)")
    yield ("wrong_slot", "view", VEC, "result == Result::Ok(p + n)", "result == Result::Ok(p)",
           "slot::use_view", "Assertion might not hold.", "assert slot == p + n;")
    yield ("push_tag", "public", VEC, "ghost_cell_mutate(key, some(value));", "", "vec::issue",
           "Cannot prove that 'none'", "close tracked::<T>(t, id.lft, slot, key)();")
    yield ("append", "view", VEC, "append_slot(id.lft, p, n);", "", "vec::issue", missing + "array_at_lft<T>",
           "close snapshot::<T, A>(t, x, v, id, p, cap, n, xs, spare, key)();")
    point = "assert points_to_at_lft(id.lft, slot, ?replacement);"
    yield ("unchanged", "view", VEC, point, point + " assert replacement == value;", "vec::issue",
           "Assertion might not hold.", "assert replacement == value;")
    yield ("stale", "public", VEC, "ghost_cell_mutate(key, some(later));", "", "vec::forget_value",
           "Cannot prove", "close tracked::<T>(t, storage, slot, key)();")
    yield ("lifetime", "public", VEC, "lifetime_inclusion_trans(k, r, storage);", "", "vec::grant",
           "Cannot prove lifetime_inclusion(k, storage)", "full_borrow_at_lft_to_full_borrow(k, storage, t, p);")
    grant = "grant('a, aid.lft, capacity, r, f, t, ptr);"
    yield ("no_forget", "public", VEC, "forget_value('a, aid.lft, t, ptr, key0);", "", push,
           "full_borrow_content_at_lft(T_typeid", grant, True)
    yield ("no_grant", "public", VEC, grant, "", push, missing + "full_borrow(",
           "close_ref_mut_own::<'a, T>(t, ptr);", True)
    yield ("lost_unwind", "public", VEC, "cancel(t, self);", "", push, missing + "[_]ghost_cell<option<T>>",
           "ghost_cell_leak::<option<T>>(key0);", True)

    def call(label, old, new, diagnostic, location, *, public=False, safe=False):
        mode, file, fn = (("public", "round_trip.rs", "round_trip::round_trip_twice") if public else
                          ("view", "slot.rs", "slot::use_view_twice"))
        return label, mode, file, old, new, fn, diagnostic, location, safe

    def claim(label, after, check, diagnostic="Assertion might not hold.", **options):
        check = "assert " + check + ";"
        return call(label, after, after + "\n            //@ " + check, diagnostic, check, **options)

    first = "ghost_cell_mutate(key, some(first));"
    final = "ghost_cell_mutate(key, some(next));"
    yield call("first", first, "assert true;", "Cannot prove", "close vec::tracked::<T>(t, id.lft, slot, key)();")
    yield call("wrong", "assert *slot |-> first;", "assert *slot |-> value;", "Cannot prove", "assert *slot |-> value;")
    yield claim("alias", "let next = final_value;", "*x |-> _", header)
    yield claim("before_end", "leak full_borrow(loan, cell);", "*x |-> _", header, public=True)
    yield call("early", "leak full_borrow(loan, cell);\n            //@ end_lifetime(loan);",
               "leak full_borrow(loan, cell);", missing + "[_]lifetime_dead_token(loan)", "borrow_end(loan,")
    yield claim("duplicate", final, "<T>.own(t, value) &*& <T>.own(t, value)", missing + "own(T_typeid)")
    yield claim("middle", final, "middle == value")
    yield claim("last", "take_prefix(xs, [next]);", "popped == Option::Some(first)")
    yield claim("zero_capacity", "assert n == cap;", "cap > 0")
    yield claim("max_zst", "let next = final_value;", "std::mem::size_of::<T>() != 0 || n + 1 < usize::MAX")
    yield claim("storage", "let next = final_value;",
                "std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft)")
    yield call("spare", "cons(some(final_value), tail(spare))", "cons(some(replacement), tail(spare))",
               "Cannot prove cons(", "cons(some(replacement), tail(spare))")
    yield call("unwind", "prefix == append(xs, [final_value])", "prefix == append(xs, [replacement])",
               "Cannot prove condition.", "prefix == append(xs, [replacement])")
    yield call("no_cancel", "vec::cancel(t, x);", "", missing + "lifetime_token(local)", "end_lifetime(local);", safe=True)
    yield call("no_retire", "vec::retire_last(t, aid.lft, base, size, capacity);", "", missing + "array_at_lft<T>",
               "close <vec::Vec<T, A>>.own(t, last);", public=True, safe=True)

    fn = "round_trip::round_trip_twice"
    live = "let next = final_value;"
    yield ("ordinary_alias", "independent", "round_trip.rs", live, live + "\n            //@ assert *x |-> _;", fn,
           header, "assert *x |-> _;")
    scope = "assert std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft) || lifetime_inclusion('a, id.lft);"
    yield ("ordinary_escape", "independent", "round_trip.rs", live, live + "\n            //@ " + scope, fn,
           "Assertion might not hold.", scope)

    # The first exchange is complete when the old owner is dropped.
    # The reference remains live until the second exchange.
    def drop_check(label, mode, old, new, diagnostic, location, prototype=False):
        file, fn = (("slot.rs", "slot::use_view_drop") if mode == "view" else
                    ("round_trip.rs", "round_trip::round_trip_drop"))
        return "drop_" + label, mode, file, old, new, fn, diagnostic, location, prototype

    active = "n < cap &*& lifetime_token(loan)"
    yield drop_check("unwind", "public", active, "false &*& " + active, "Cannot prove false", "false &*& " + active)
    yield drop_check("flag", "independent", "//@ close exists(true);", "//@ close exists(false);",
                     missing + "vec::Vec<T, A>", "Vec(currentThread, ?before, id, p, cap, ?len)")
    end = "                end_lifetime(local);\n                borrow_end(local, state);"
    yield drop_check("dead", "view", end, "                borrow_end(local, state);",
                     missing + "[_]lifetime_dead_token(", "borrow_end(local, state);", True)
    prefix = "assert array_at_lft(aid0.lft, p0, n0 + 1, append(orig, [replacement]));"
    yield drop_check("record", "independent", prefix, prefix.replace("replacement", "final_value"),
                     "Cannot prove", "append(orig, [final_value])", True)
    yield drop_check("size", "public", prefix, prefix.replace("n0 + 1", "n0"), missing + "array_at_lft<T>",
                     "n0, append(orig, [replacement])", True)
    yield drop_check("spare", "view", "tail(free));", "free);", "Cannot prove rest", "cap0 - (n0 + 1), free);", True)
    yield drop_check("reuse", "public", "assert foreach(append(orig, [replacement]), own(t));",
                     "assert <T>.own(t, replacement);", missing + "own(T_typeid)", "assert <T>.own(t, replacement);", True)
    for label, mode, when, claim, diagnostic in (
        ("alias", "independent", "close exists(true);", "assert *x |-> _;", header),
        ("owner", "public", "open exists(true);", "assert <T>.own(t, value);", missing + "own(T_typeid)"),
    ):
        yield drop_check(label, mode, when, when + "\n            //@ " + claim, diagnostic, claim)
    yield drop_check("wrong", "view", "assert *slot |-> first;", "assert *slot |-> value;",
                     "Cannot prove", "assert *slot |-> value;")

    # The loop closes and reopens the same initialized slot on every step.
    def loop_check(label, mode, old, new, diagnostic, location, prototype=False, executable=False):
        file, fn = (("slot.rs", "slot::use_view_many") if mode == "view" else
                    ("round_trip.rs", "round_trip::round_trip_many"))
        return "loop_" + label, mode, file, old, new, fn, diagnostic, location, prototype, executable

    live = "assert *slot |-> inside;"
    yield loop_check("alias", "public", live, live + "\n                //@ assert *x |-> _;", header, "assert *x |-> _;")
    yield loop_check("stale", "independent", "ghost_cell_mutate(key, some(outside));", "assert true;",
                     "Cannot prove", "close vec::tracked::<T>(t, id.lft, slot, key)();")
    yield loop_check("initial", "view", live, "assert *slot |-> initial;", "Cannot prove", "assert *slot |-> initial;")
    yield loop_check("close", "public", "close_full_borrow(cell);", "assert true;",
                     missing + "lifetime_token(loan)", "lifetime_token(func_lft) &*& lifetime_token(loan)")
    end = "let next = if count % 2 == 0 { initial } else { input };"
    for label, mode, claim in (
        ("zero", "public", "count != 0"),
        ("max", "view", "count < usize::MAX"),
        ("parity", "independent", "inside == initial"),
    ):
        check = "assert " + claim + ";"
        yield loop_check(label, mode, end, end + "\n            //@ " + check, "Assertion might not hold.", check)
    after = "open exists(true);"
    yield loop_check("owner", "public", after, after + "\n                //@ assert <T>.own(t, outside);",
                     missing + "own(T_typeid)", "assert <T>.own(t, outside);")
    prefix = "assert foreach(append(orig, [if count % 2 == 0 { value } else { replacement }]), own(t));"
    yield loop_check("unwind", "view", prefix, "assert foreach(append(orig, [value]), own(t));", missing + "foreach<T>",
                     "assert foreach(append(orig, [value]), own(t));", True)
    for label, old, new, diagnostic, location in (
        ("early", "if left == 0 {", "if left <= 1 {", "Cannot prove value0 == (%(count, 2)",
         "ghost_cell::<option<T>>(key, some(if count % 2"),
        ("step", "left -= 1;", "left -= 2;", "Potential arithmetic underflow.", "left -= 2;"),
        ("discard", "if discard {\n                //@ open exists(false);",
         "if !discard {\n                //@ open exists(false);",
         "Cannot prove get_returned::Returned_original", "result.original == (if discard"),
        ("result", "Returned { original: pending, popped }", "Returned { original: popped, popped: pending }",
         "Cannot prove get_returned::Returned_popped", "result.popped == Option::Some("),
    ):
        yield loop_check(label, "public", old, new, diagnostic, location, executable=True)


def reject(case):
    label, mode, file, old, new, fn, diagnostic, location, *options = case
    prototype, executable = (options + [False, False])[:2]
    source = mode + "_unwind"
    if file != VEC:
        # Restrict shared anchors to the selected caller.
        body = Path(source, file).read_text()
        old_body = body[body.index("fn " + fn.split("::")[-1] + "<"):].split("\nfn ", 1)[0]
        old, new = old_body, change(old_body, old, new)
    if executable:
        c.require(GHOST.findall(old) == GHOST.findall(new), "Changed proof in " + label)
        shutil.copytree(source, label)
        path = Path(label, file)
        path.write_text(change(path.read_text(), old, new))
        c.run("Rustc " + label, ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(),
                                "--crate-type=lib", "--emit=metadata", "lib.rs"], cwd=label)
    else:
        c.mutate_ghost(source, label, file, (old, new))

        def rust(tree):
            return GHOST.sub("", Path(tree, file).read_text()).split()

        c.require(rust(source) == rust(label), "Changed Rust in " + label)
    c.audit_assumptions(label)
    cmd = [str(closed.BIN / "verifast"), "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"]
    log = c.run(label, cmd, negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    context = (f"Function '{fn}': Function prototype implementation check" if prototype
               else f"Verifying function '{fn}'")
    c.require(diagnostic in first and location in log and ": note: " + context in log, log[-3500:])
    print("Rejected", label, "in", fn)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    stage()
    print("All three checks run without -allow_assume. Only the public push prototype uses conditional backing.")
    cases = [(mode, panic) for mode in MODES for panic in PANICS]
    mutants = list(controls())
    with ThreadPoolExecutor(max_workers=workers) as pool:
        list(pool.map(compare, PANICS))
        for panic in PANICS:
            # Verify the scalar helper before its contract is imported.
            list(pool.map(verify, [(mode, panic) for mode in MODES]))
        list(pool.map(closed.refine, cases))
        list(pool.map(reject, mutants))
    print(f"Tracked loan checks passed. {len(cases)} proofs, {len(cases)} refinements and {len(mutants)} expected failures.")


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-tracked-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
