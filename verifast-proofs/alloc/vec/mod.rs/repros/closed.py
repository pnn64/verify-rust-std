"""Recheck both public methods at a closed borrow interface."""
from pathlib import Path
import os
import re
import resource
import time
import shutil
import tempfile
from concurrent.futures import ThreadPoolExecutor

import check as c
import direct
from functional import GHOST, add_copy
from indexed import change, section

HERE = Path(__file__).resolve().parent
VEC = "vec/mod.rs"


def method(code, name):
    return section(code, "    pub fn " + name, "\n    }\n\n    ///").removesuffix("\n\n    ///")


def unwind(fn):
    # The body obtains the header and storage by opening the borrow.
    # Bind the old state existentially if an accessor unwinds.
    spec = section(fn, "    on_unwind_ens\n", ";")
    if "thread_token" in spec:
        spec = change(spec, "thread_token(currentThread) &*& ", "")
    else:
        spec = change(spec, "n > 0 &*& ", "")
        spec = change(spec, "ref_readonly_end_token(?header", "n > 0 &*& ref_readonly_end_token(?header")
    spec = change(spec, "Vec(currentThread, v, id, p, cap, n)", "Vec(currentThread, ?v, ?id, ?p, ?cap, ?n)")
    spec = change(spec, ", n, xs)", ", n, ?xs)")
    return change(spec, "cap - n, spare)", "cap - n, ?spare)")


OPEN = """        //@ open slot::contents::<T, A>(currentThread, self)();
        //@ assert *self |-> ?v;
        //@ assert Vec(currentThread, v, ?id, ?p, ?cap, ?n);
        //@ assert array_at_lft(id.lft, p, n, ?xs);
        //@ assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
        //@ Vec_inv();"""


def push(old, ordinary):
    # The body always returns a closed slot on success. Only the public
    # prototype must convert the slot for the full receiver lifetime.
    setup = "ordinary_receiver" if ordinary else "split_receiver"
    convert = "grant::<T, A>('a, 'a, _t, ptr);"
    if ordinary:
        convert = """open held::<T, A>('a, _t, ptr);
                        open exists(?storage);
                        if std::mem::size_of::<T>() == 0 {
                            lend_zst('a, storage, _t, ptr);
                        } else {
                            if lifetime_inclusion('static, storage) {
                                static_outlives('a);
                                lifetime_inclusion_trans('a, 'static, storage);
                            } else {
                                BOUND
                                lifetime_inclusion_trans('a, lft_of_type::<A>(), storage);
                            }
                            full_borrow_at_lft_to_full_borrow('a, storage, _t, ptr);
                        }""".replace("BOUND", c.BOUND)
    contract = """    /*@
    req thread_token(currentThread) &*& <T>.own(currentThread, value) &*&
        [?frac]lifetime_token(?loan) &*& full_borrow(loan, slot::contents::<T, A>(currentThread, self));
    @*/
    /*@
    ens thread_token(currentThread) &*& [frac]lifetime_token(loan) &*&
        match result {
            Result::Ok(slot) => held::<T, A>(loan, currentThread, slot),
            Result::Err(item) => item == value &*& <T>.own(currentThread, item)
        };
    @*/
    /*@
""" + change(unwind(old), "    on_unwind_ens", """    on_unwind_ens thread_token(currentThread) &*&
        close_full_borrow_token_strong_(loan, slot::contents::<T, A>(currentThread, self), frac) &*&""") + """
    @*/
    /*@
    safety_proof {
        SETUP::<T, A>('a, _t, self);
        let outcome = call();
        match outcome {
            unwinding => { unwind_push(_t, self, 'a, _q_a); }
            returning(ret) => {
                match ret {
                    Result::Ok(ptr) => {
                        CONVERT
                        close_ref_mut_own::<'a, T>(_t, ptr);
                    }
                    Result::Err(item) => {}
                }
                close <std::result::Result<&'a mut T, T>>.own(_t, ret);
            }
        }
    }
    @*/"""
    contract = contract.replace("SETUP", setup).replace("CONVERT", convert)
    body = change(old, section(old, "    /*@\n    req", "    }\n    @*/"), contract)
    body = change(body, "        //@ Vec_inv();", """        //@ open_full_borrow_strong_(loan, slot::contents::<T, A>(currentThread, self));
""" + OPEN)
    err = "            return Err(value);"
    body = change(body, err, """            //@ close slot::contents::<T, A>(currentThread, self)();
            //@ close_receiver(loan, currentThread, self);
""" + err)
    ok = "        Ok(unsafe { &mut *end })"
    return change(body, ok, """        //@ Vec_inv();
        //@ defer_slot(loan, currentThread, self, id, p, n);
        //@ close exists(id.lft);
        //@ close held::<T, A>(loan, currentThread, end);
""" + ok)


def pop(old):
    contract = """    /*@
    req slot::contents::<T, A>(currentThread, self)();
    @*/
    /*@
    ens slot::contents::<T, A>(currentThread, self)() &*& <std::option::Option<T>>.own(currentThread, result);
    @*/
    /*@
""" + unwind(old) + """
    @*/
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?v0);
        close slot::contents::<T, A>(_t, self)();
        let outcome = call();
        match outcome {
            returning(ret) => {
                open slot::contents::<T, A>(_t, self)();
                close <Vec<T, A>>.own(_t, *self);
            }
            unwinding => {
                unwind_pop(_t, self);
                open slot::contents::<T, A>(_t, self)();
                close <Vec<T, A>>.own(_t, *self);
            }
        }
    }
    @*/"""
    body = change(old, section(old, "    /*@\n    req", "    }\n    @*/"), contract)
    body = change(body, "        //@ Vec_inv();", OPEN)
    for indent, item in ((12, "None"), (16, "Some(last)")):
        end = " "*indent + item
        body = change(body, end, " "*indent + "//@ close slot::contents::<T, A>(currentThread, self)();\n" +
                      " "*indent + "//@ close <std::option::Option<T>>.own(currentThread, Option::"+item+");\n"+end)
    return body


def caller(ordinary):
    reborrow = (c.HERE / "reborrow.rs").read_text()
    child = section(reborrow, "pred saved(", "// Borrow a fraction").removesuffix("// Borrow a fraction")
    contents = section(direct.ordinary_view(), "pred_ctor contents<T, A>", ";")
    failure = section(reborrow, "    Vec::<T, A>(currentThread, ?before", "    };")
    failure = failure.replace("Vec_full_borrow_content", "contents")
    client = (HERE / "closed_client.rs").read_text()
    client = change(client, "CONTENTS", contents)
    client = change(client, "CHILD", child.rstrip())
    client = change(client, "RECEIVER", "ordinary_receiver" if ordinary else "split_receiver")
    client = change(client, "UNWIND", failure.strip())
    client = change(client, "FAILURE", failure.strip().replace("currentThread", "t").replace("'a", "parent"))
    return client


def project_methods(code, mode):
    source = (c.HERE / "verified" / VEC).read_text()
    for name in (c.POP, c.PUSH):
        old = method(code, name)
        new = push(old, mode != "scoped") if name == c.PUSH else pop(old)
        c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed Rust " + name)
        code = change(code, old, new)
    # Only the public prototype consumes the auxiliary receiver evidence.
    lemma = (HERE / "closed_lemmas.rs").read_text()
    if mode in ("view", "scoped"):
        lemma = lemma[lemma.index("/*@\n// Both caller"):]
    if mode == "scoped":
        lemma += (c.HERE / "split.rs").read_text().split("/*@\ninductive")[0]
    # The cleanup rules take exactly the resources exposed on unwind.
    for tag, name in (("PUSH_FAILURE", c.PUSH), ("POP_FAILURE", c.POP)):
        spec = section(method(code, name), "    on_unwind_ens", ";").split("    on_unwind_ens", 1)[1].strip()
        spec = spec.removeprefix("thread_token(currentThread) &*&").strip()
        lemma = change(lemma, tag, spec.replace("currentThread", "t").replace("self", "x"))
    finish = section(direct.ordinary_view(), "lem finish<T, A>", "\n}")
    finish = finish.replace("contents", "slot::contents").replace("lem finish", "lem close_receiver")
    return code + "\n/*@\n" + direct.ordinary_slot(source) + "\n" + finish + "\n@*/\n" + lemma


def view_client():
    # Keep ordinary permissions with an actual reference to covariant Vec.
    view = direct.ordinary_view()
    view = change(view, section(view, "lem finish<T, A>", "\n}"), "")
    client = caller(True)
    block = section(client, "/*@\npred_ctor contents<T, A>", ";")
    client = change(client, block, "use core::marker::PhantomData;\n" + view + "\n/*@")
    proof = client[client.index("fn use_plain"):]
    header, rest = proof.split("safety_proof {")
    header = change(header, "x: &'a mut Vec<T, A>", "view: Loan<'a, T, A>")
    k = header.index("/*@")
    header = header[:k] + re.sub(r"\bx\b", "view.ptr", header[k:])
    rest = change(rest, "    vec::ordinary_receiver::<T, A>('a, _t, x);",
                  "    open <Loan<'a, T, A>>.own(_t, view);\n    let x = view.ptr;")
    rest = change(rest, "    match x.push", "    let x = view.ptr;\n    match x.push")
    return change(client, proof, header + "safety_proof {" + rest)


def private_push(code, annotated):
    code = add_copy(code, "Vec", c.PUSH, annotated)
    code = change(code, "self.buf.vf_capacity()", "self.buf.capacity()")
    return change(code, "self.vf_as_mut_ptr()", "self.as_mut_ptr()")


def stage(mode):
    # All modifications here are in a fresh temporary workspace.
    root = Path(mode)
    path = root / VEC
    if mode == "view":
        # Project the closed contracts onto the covariant definitions using
        # the same private-copy generator as the main suite.
        source = Path("verified", VEC)
        before = source.read_text()
        try:
            source.write_text(project_methods(before, mode))
            c.project("verified", mode, c.SELECTED)
        finally:
            source.write_text(before)
        c.add_client_result(mode)
        client = view_client()
        client = change(client, "x.pop()", "unsafe { x.vf_pop() }")
    else:
        if mode == "scoped":
            c.add_guard("base", mode, c.BOUND)
        else:
            shutil.copytree("base", mode)
        code = project_methods(path.read_text(), mode)
        if mode == "independent":
            code = private_push(code, True)
        path.write_text(code)
        client = caller(mode != "scoped")
        lib = root / "lib.rs"
        lib.write_text(change(change(lib.read_text(), "\nmod round_trip;", ""), "\nmod reborrow;", ""))
        for old in ("round_trip.rs", "reborrow.rs"):
            (root / old).unlink()
    if mode in ("independent", "view"):
        client = change(client, "x.push_within_capacity(value)", "unsafe { x.vf_push_within_capacity(value) }")
    with (root / "lib.rs").open("a") as out:
        out.write("\nmod slot;\n")
    (root / "slot.rs").write_text(client)
    for panic in ("abort", "unwind"):
        tree = mode + "_" + panic
        shutil.copytree(root, tree)
        if panic == "abort":
            modules = [] if mode == "view" else [("raw_vec/mod.rs", 3), (VEC, 3 if mode == "independent" else 4)]
            c.abort_outcomes(tree, ("slot.rs", 1), *modules)
        else:
            c.import_constant(tree)
        if mode != "ordinary":
            c.audit_assumptions(tree)
        else:
            # One bound in the public Ok arm of this projection only.
            code = Path(tree, VEC).read_text()
            safety = section(method(code, c.PUSH), "    safety_proof {", "    @*/")
            site = section(safety, "Result::Ok(ptr) => {", "close_ref_mut_own::<'a, T>")
            guard = "if std::mem::size_of::<T>() == 0 {"
            fallback = "if lifetime_inclusion('static, storage) {"
            branch = "lifetime_inclusion_trans('a, 'static, storage);\n                            } else {\n                                " + c.BOUND
            c.require(site.index(guard) < site.index(fallback) < site.index(branch), "Review bound scope")
            found = [(f.relative_to(tree).as_posix(), line.strip()) for f in Path(tree).rglob("*.rs")
                     for ghost in GHOST.findall(f.read_text()) for line in ghost.splitlines()
                     if re.search(r"\bassume(?:_correct)?\b", line)]
            c.require(found == [(VEC, c.BOUND)], "Review ordinary bound " + str(found))


MODES = ("scoped", "ordinary", "independent", "view")
BIN = Path(os.environ["VERIFAST_HOME"]) / "bin"


def prepare():
    c.prepare()
    c.fixed_parameters("verified", "base", clients=False)
    for mode in MODES:
        stage(mode)


def verify(case):
    mode, panic = case
    tree = mode + "_" + panic
    flags = c.ABORT if panic == "abort" else c.UNWIND
    cmd = [str(BIN / "verifast"), "-skip_specless_fns", "-verbose", "1"]
    if mode == "ordinary":
        cmd.append("-allow_assume")
    log = c.run("Proof " + tree, [*cmd, *flags, tree + "/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if panic == "abort":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            private = mode == "view" or mode == "independent" and name == c.PUSH
            c.check_body(log, prefix + ("vf_" if private else "") + name, safe=not private)
    c.check_body(log, "slot::use_plain", safe=True)
    for name in ("vec::grant", "vec::defer_slot", "vec::close_receiver", "vec::unwind_push", "vec::unwind_pop",
                 "slot::recover", "slot::end_child"):
        c.require("Verifying function '" + name + "'" in log, "Missing " + name)
    if mode == "view":
        c.check_body(log, "slot::from_borrow", safe=False)
        for name in ("Loan_send", "Loan_own_mono"):
            c.check_body(log, "slot::" + name, safe=True)
    else:
        fn = "vec::split_receiver" if mode == "scoped" else "vec::ordinary_receiver"
        c.check_body(log, fn, safe=False)
    print(tree, "checked both bodies, all accessors, safe client, slot and recovery rules")
    print(tree, log.strip().splitlines()[-1])


def refine(case):
    mode, panic = case
    tree = mode + "_" + panic
    before = tree + "_original"
    shutil.copytree(tree, before)
    for module in c.MODULES:
        source = "body_original" if mode == "view" else "fixed"
        code = Path(source, module).read_text()
        if mode == "independent" and module == VEC:
            code = private_push(code, False)
        Path(before, module).write_text(code)
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    log = c.run("Refinement " + tree, [str(BIN / "refinement-checker"), *c.REFINE[1:], args,
                                      before + "/lib.rs", tree + "/lib.rs"])
    c.require("No refinement errors found" in log, log[-3000:])
    for prefix, names in c.SELECTED.values():
        for name in names:
            private = mode == "view" or mode == "independent" and name == c.PUSH
            for tag in (("", "vf_") if private else ("",)):
                fn = prefix + tag + name
                c.require("Checking function body " + fn + "\n" in log, "Missing refinement " + fn)
    count = 2 if mode == "view" else 1
    c.require(log.count("Entering inlined call of vec::" + c.MAXIMUM) == count, "Missing scalar refinement")
    print(tree, "refined the public methods, accessors and all selected copies")


def rustc(tree, args):
    return c.run("MIR " + tree, ["rustc", "+nightly-2026-09-25", *args.split(),
                                "-Zunpretty=mir", "--crate-type=lib", "lib.rs"], cwd=tree)


def check_mir(panic):
    args = c.ARGS if panic == "abort" else c.UNWIND_ARGS
    # Compile the exact-value client and the two closed clients on the
    # original declarations and public methods. No additional bounds.
    tree = "production_" + panic
    shutil.copytree("original", tree)
    c.add_client_result(tree)
    c.add_round_trip(tree)
    view = change(view_client(), "fn use_plain", "fn use_view")
    Path(tree, "slot.rs").write_text(view)
    Path(tree, "plain.rs").write_text(caller(True))
    with Path(tree, "lib.rs").open("a") as out:
        out.write("\nmod slot;\nmod plain;\n")
    compiled = rustc(tree, args)

    def body(code, name):
        block, = re.findall("^fn " + name + r"\(.*?^}", code, re.M | re.S)
        return block.replace("fn " + name + "(", "fn use_plain(")

    exact = body(compiled, "round_trip")
    plain = body(compiled, "use_plain")
    c.require(plain == exact, "Closed and exact-value clients differ")
    for mode in MODES:
        compiled_proof = rustc(mode + "_" + panic, args)
        c.check_constant(compiled_proof)
        actual = body(compiled_proof, "use_plain")
        reference = body(compiled, "use_view") if mode == "view" else plain
        for op in (c.PUSH, c.POP):
            if mode == "view" or mode == "independent" and op == c.PUSH:
                actual = change(actual, "::vf_" + op + "(", "::" + op + "(")
        c.require(actual == reference, "Public client MIR differs in " + mode)
        for op in ("::push_within_capacity(", "core::mem::replace::<T>(", "::pop("):
            c.require(actual.count(op) == 1, "Missing " + op)
        if panic == "unwind":
            c.require(len(re.findall(r"\(cleanup\): \{\s*drop\(", actual)) == 2, "Review the cleanup drops")
        for method_name in (c.POP, c.PUSH):
            prefix = r"^fn vec::<impl at [^\n]+>::"
            suffix = method_name + r"\(_1: &mut Vec<.*?^}"
            public, = re.findall(prefix + suffix, compiled_proof, re.M | re.S)
            if mode == "view" or mode == "independent" and method_name == c.PUSH:
                private, = re.findall(prefix + "vf_" + suffix, compiled_proof, re.M | re.S)
                c.require(public == private.replace("::vf_", "::"), "Changed private " + method_name)
    print("All caller and target copy MIR checks passed in", panic)


def controls():
    # Test the closed interface independently of the ordinary public
    # prototype, then check precisely where that prototype needs the bound.
    give = "vec::grant::<T, A>(k, access, t, slot);"
    handoff = "defer_slot(loan, currentThread, self, id, p, n);"
    client = "slot::use_plain"
    push_fn = c.VEC + c.PUSH
    missing = "No matching heap chunks: "
    token = missing + "[frac]lifetime_token(loan)"
    header = missing + "points_to_<vec::Vec<T, A>>"
    yield ("no_inclusion", "independent", VEC, "lifetime_inclusion_trans(access, lft_of_type::<A>(), storage);",
           "", "vec::grant", "Cannot prove lifetime_inclusion(access, storage)", "full_borrow_at_lft_to_full_borrow(access,")
    yield ("open_error", "scoped", VEC, "close_receiver(loan, currentThread, self);",
           "assert true;", push_fn, token, "[frac]lifetime_token(loan)")
    yield ("retain_header", "scoped", VEC, handoff, handoff + "\n        //@ assert *self |-> _;",
           push_fn, header, "assert *self |-> _;")
    yield ("lose_token", "scoped", VEC, "close_receiver(loan, t, x);", "",
           "vec::unwind_push", token, "ens [frac]lifetime_token(loan)")
    yield ("no_retirement", "scoped", VEC, "    retire_last(t, id.lft, p, n, cap);", "",
           "vec::unwind_pop", missing + "array_at_lft<T>", "close slot::contents::<T, A>(t, x)();")
    yield ("no_inverse", "independent", VEC, "            close <Vec<T, A>>.own(t, w);", "",
           "vec::ordinary_receiver", missing + "vec::Vec_own", "close Vec_full_borrow_content::<T, A>(t, x)();")
    yield ("whole_child", "independent", "slot.rs", give, give.replace("access", "k"),
           client, "Cannot prove sizeof(T_typeid) = 0 || lifetime_inclusion(k, lft_of_type(A_typeid))",
           "vec::grant::<T, A>(k, k, t, slot);")
    yield ("whole_call", "independent", "slot.rs", give, give.replace("access", "func_lft"),
           client, "Cannot prove lifetime_inclusion(func_lft, k)", "vec::grant::<T, A>(k, func_lft, t, slot);")
    yield ("early_parent", "independent", "slot.rs", "open_full_borrow_content(t, slot);", "assert *x |-> _;",
           client, header, "assert *x |-> _;")
    yield ("no_push_recovery", "independent", "slot.rs", "vec::unwind_push(t, x, k, q);", "",
           "slot::recover", missing + "[q]lifetime_token(lifetime_intersection(parent, local))",
           "end_child(parent, local, receiver, q);")
    yield ("no_pop_recovery", "independent", "slot.rs", "vec::unwind_pop(t, x);", "",
           "slot::recover", missing + "slot::contents(", "close_full_borrow(receiver);")
    yield ("no_child_token", "independent", "slot.rs", "open_lifetime_intersection_token(q, func_lft, k);",
           "assert true;", client, missing + "[q]lifetime_token(lifetime_intersection", "end_child('a, local, receiver, q);")
    yield ("no_grant", "independent", "slot.rs", give, "assert true;", client,
           missing + "full_borrow(lifetime_intersection(func_lft, k)", "open_full_borrow(q, access, cell);")
    yield ("raw_header", "independent", "slot.rs", "let popped = x.pop();",
           "let popped = x.pop();\n            //@ assert *x |-> _;", client, header, "assert *x |-> _;")
    yield ("ordinary_bound", "ordinary", VEC, c.BOUND, "assert lifetime_inclusion('a, lft_of_type::<A>()) == true;",
           push_fn, "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))",
           "assert lifetime_inclusion('a, lft_of_type::<A>()) == true;")


def reject(case):
    label, mode, file, old, new, fn, diagnostic, location = case
    c.mutate_ghost(mode + "_unwind", label, file, (old, new))
    c.audit_assumptions(label)
    cmd = [str(BIN / "verifast"), "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"]
    log = c.run(label, cmd, negative=True)
    first = next((line for line in log.splitlines() if ": error:" in line), "")
    context = ("Function '" + fn + "': Function prototype implementation check" if mode == "ordinary"
               else "Verifying function '" + fn + "'")
    c.require(diagnostic in first and location in log and ": note: " + context in log, log[:3200])
    print("Rejected", label, "in", fn)


def main():
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    print("Only the ordinary public push prototype uses the conditional Rust lifetime premise.")
    prepare()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for panic in ("abort", "unwind"):
            # Check the scalar helper before any proof imports its contract.
            check_mir(panic)
            list(pool.map(verify, [(mode, panic) for mode in MODES]))
        cases = [(mode, panic) for mode in MODES for panic in ("abort", "unwind")]
        list(pool.map(refine, cases))
        list(pool.map(reject, controls()))


if __name__ == "__main__":
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="vf-closed-") as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print("Closed interface passed. Eight proofs, eight refinements and fifteen expected failures.")
    print(f"Elapsed {time.monotonic() - start:.1f}s, maximum child RSS {rss} KiB on Linux")
