"""Recheck the push body with a loan that keeps its backing lifetime until use."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import tempfile

import check as c
import direct
from repros.deferred_exact import add_exact
from functional import GHOST, add_copy
from guarded import SLOT_CONDITION
from indexed import change, section

HERE = Path(__file__).resolve().parent
TOOL = str(Path(os.environ["VERIFAST_HOME"]) / "bin/verifast")
VEC = "vec/mod.rs"
PUSH = "    pub(crate) unsafe fn vf_push_within_capacity"
LOAN = "    pub(crate) unsafe fn deferred_push"


def clients(vec):
    code = (HERE / "deferred.rs").read_text()
    # Share the exact exceptional exits. The receiver is named x here.
    push = section(vec, "    pub fn push_within_capacity", "    safety_proof")
    unwind = section(push, "on_unwind_ens\n", ";").removeprefix("on_unwind_ens\n")
    unwind = unwind.replace("self", "x").replace("struct_Vec_padding", "vec::struct_Vec_padding")
    code = change(code, "    // PUSH_UNWIND", unwind)
    req = section(code, "/*@\nreq thread_token", ";\n@*/")
    # issue uses the same receiver and unwind resources as acquire. Its
    # prototype gets the first inclusion from the caller's private witness
    # and the second from the Rust bound. Its result has no private type.
    grant = change(req, "<T>.own(t, value);", """<T>.own(t, value) &*&
    lifetime_inclusion('k, lft_of_type::<A>()) == true &*& lifetime_inclusion('k, 'a) == true;""")
    post = section(code, "/*@\nens thread_token", ";\n@*/")
    post = change(post, "s.ptr == p + n &*& <Slot<'a, T, A>>.own(t, s)",
                  "s == p + n &*& full_borrow('k, <T>.full_borrow_content(t, s))")
    tail = section(code, "/*@\non_unwind_ens", "}\n@*/")
    slot_result = "close <std::result::Result<Slot<'a, T, A>, T>>.own(_t, ret);"
    proof = change(tail, "let outcome = call();", "open <Permit<'k, A>>.own(_t, permit);\n    let outcome = call();")
    proof = change(proof, slot_result,
                   """match ret {
                Result::Ok(ptr) => { close_ref_mut_own::<'k, T>(_t, ptr); }
                Result::Err(item) => {}
            }
            close <std::result::Result<&'k mut T, T>>.own(_t, ret);""")
    code = change(code, "// ISSUE_CONTRACT", "\n".join((grant, post, proof)))
    req = change(req, "<T>.own(t, value);", "<T>.own(t, value) &*& <T>.own(t, replacement);")
    ens = """/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    <T>.own(t, result.original) &*& <std::option::Option<T>>.own(t, result.popped) &*&
    if n == cap { result.original == value &*& result.popped == Option::Some(replacement) }
    else { n < cap &*& result.popped == Option::None };
@*/"""
    tail = change(tail, slot_result,
                  "close <returned::Returned<T, std::option::Option<T>>>.own(_t, ret);")
    code = change(code, "// RECEIVE_CONTRACT", "\n".join((req, ens, tail)))
    original = (c.HERE / "reborrow.rs").read_text()
    end = "// Borrow a fraction"
    child = section(original, "/*@\n// The caller", end).removesuffix(end) + "@*/"
    proof = section(original, "/*@\nreq thread_token", "}\n@*/")
    code = change(code, "// CHILD_LEMMAS", child)
    code = change(code, "// REBORROW_CONTRACT", proof)
    # Reserve part of the child token for let_lft in resume_loan.
    # Return it on unwind so the prototype can still end the child.
    proof = change(proof, "close_full_borrow_token_strong_(k, receiver, q) &*&",
                   "[q/2]lifetime_token(k) &*& close_full_borrow_token_strong_(k, receiver, q/2) &*&")
    proof = change(proof, """        close_full_borrow_token_strong_(k, Vec_full_borrow_content::<T, A>(currentThread, x), q) &*&""",
                   """        [q/2]lifetime_token(k) &*&
        close_full_borrow_token_strong_(k, Vec_full_borrow_content::<T, A>(currentThread, x), q/2) &*&""")
    proof = change(proof, "    open_full_borrow_strong_(k, receiver);", """    close [q/2]saved(k);
    open_full_borrow_strong_(k, receiver);
    open [q/2]saved(k);""")
    proof = change(proof, ".own(currentThread, result.popped);", """.own(currentThread, result.popped) &*&
    if n == cap { result.original == value &*& result.popped == Option::Some(replacement) }
    else { n < cap };""")
    proof = change(proof, "h == 1/2 &*& len > 0", "h == 1/2 &*& n < cap &*& len > 0")
    return change(code, "// RESUME_CONTRACT", proof)


def borrowed_view(code):
    code = change(code, "//@ use vec::{Vec, Vec_full_borrow_content};",
                  "//@ use vec::Vec;\n\n" + direct.ordinary_view())

    # Passing Loan directly at a block-local let_lft region triggers
    # an unbound typeid in the pinned translator. Name that parameter
    # on an adapter with the exact functional contract of receive.
    start = code.index("fn receive<'a,")
    bridge = section(code[start:], "fn receive", "/*@\nsafety_proof {").removesuffix("/*@\nsafety_proof {")
    bridge = change(bridge, "fn receive", "unsafe fn pass_child").replace("Vec_full_borrow_content", "contents")
    bridge += """{
    let child = Loan { ptr: x, _t: PhantomData, _a: PhantomData };
    receive/*@::<T, A, 'a>@*/(child, value, replacement)
}
"""

    def adapt(m):
        fn = change(m[0], "x: &'a mut Vec<T, A>", "view: Loan<'a, T, A>")
        pre, safety = fn.split("safety_proof {", 1)
        safety, body = safety.split("@*/\n{", 1)
        pre = re.sub(r"\bx\b", "view.ptr", pre)
        safety = """\n    open <Loan<'a, T, A>>.own(_t, view);
    let x = view.ptr;""" + safety
        if "fn issue" in fn or "fn receive" in fn:
            body = change(body, "(x, value", "(view, value")
        else:
            body = "\n    let x = view.ptr;" + body
        code = pre + "safety_proof {" + safety + "@*/\n{" + body
        code = code.replace("Vec_full_borrow_content", "contents").replace("vec::finish_receiver(", "finish(")
        # contents already exposes the whole header and the array resources.
        code = re.sub(r"^.*(?:<vec::Vec<T, A>>\.own|open_points_to\(|close_points_to\().*\n", "", code, flags=re.M)
        if "fn reuse" not in fn and "fn resume_loan" not in fn:
            restore = "            vec::restore_header(x, 1, v0);"
            code = change(code, restore, "            assert Vec(_t, ?v0, _, _, _, _);\n" + restore)
        return code.replace("let popped = x.pop();", "let popped = unsafe { x.vf_pop() };")

    code, count = re.subn(r"^fn (?:acquire|issue|receive|reuse|resume_loan)<'a[,:].*?\n@\*/\n\{.*?^\}\n",
                          adapt, code, flags=re.S | re.M)
    c.require(count == 5 and "lifetime_inclusion('a, r)" not in code, "Review the five borrowed clients")
    call = "receive/*@::<T, A, 'b>@*/(x, pair.original, pair.popped)"
    code = change(code, call, "unsafe { " + call.replace("receive", "pass_child") + " }")
    return code + "\n" + bridge


def inverse(vec, covariant):
    # Stop just before the original lifetime conversion. Retain the whole
    # restore_full_borrow_ proof, including arbitrary future replacement.
    if covariant:
        return direct.ordinary_slot(vec)
    lend = section(vec, "lem lend_slot<T, A>", "\n}")
    step = lend.index("    if std::mem::size_of::<T>() == 0 {")
    defer = change(lend[:step] + "}", "lend_slot", "defer_slot")
    defer = change(defer, f"req {SLOT_CONDITION} &*&\n        ", "req ")
    defer = change(defer, "full_borrow(k, <T>.full_borrow_content(t, base + len))",
                   "full_borrow(k, full_borrow_content_at_lft(aid.lft, t, base + len))")
    # The old safe_reborrow client still needs the ordinary conversion.
    old = lend[:lend.index("    // Return just the slot.")] + """    let slot = base + len;
    defer_slot(k, t, x, aid, base, len);
""" + lend[step:]
    return defer + "\n\n" + old


def deferred_push(code, covariant):
    # Two proofs of one Rust body. Keep the original value-level specification
    # alongside the second contract that returns the protected loan.
    original = section(code, PUSH, "\n    } }")
    other = change(original, "vf_push_within_capacity", "deferred_push")
    receiver = "slot::contents" if covariant else "Vec_full_borrow_content"
    receiver += "::<T, A>(currentThread, self)"
    other = change(other, "req thread_token(currentThread) &*&", f"""req thread_token(currentThread) &*&
        close_full_borrow_token_strong_(?k, {receiver}, ?frac) &*&""")
    other = change(other, "on_unwind_ens\n", f"""on_unwind_ens
        close_full_borrow_token_strong_(k, {receiver}, frac) &*&
""")
    other = change(other, section(other, "    ens thread_token", ";"), """    ens thread_token(currentThread) &*& [frac]lifetime_token(k) &*&
        if n == cap {
            result == Result::Err(value) &*& <T>.own(currentThread, value)
        } else {
            n < cap &*& result == Result::Ok(p + n) &*& slot::delayed::<T, A>(currentThread, k, p + n)
        };""")
    failure = """            //@ close slot::contents::<T, A>(currentThread, self)();
            //@ slot::finish(k, currentThread, self);
""" if covariant else """            //@ close <Vec<T, A>>.own(currentThread, v);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ close Vec_full_borrow_content::<T, A>(currentThread, self)();
            //@ finish_receiver(k, currentThread, self);
"""
    err = "            return Err(value);"
    ok = "        Ok(unsafe { &mut *end })"
    other = change(other, err, failure + err)
    other = change(other, ok, """        //@ Vec_inv();
        //@ defer_slot(k, currentThread, self, id, p, n);
        //@ close exists(id.lft);
        //@ close slot::delayed::<T, A>(currentThread, k, end);
""" + ok)
    c.require(GHOST.sub("", other).replace(LOAN, PUSH).split() == GHOST.sub("", original).split(),
              "Executable push copies differ")
    return change(code, original, original + "\n\n" + other)


def stage(tree, covariant, unwind):
    root = Path(tree)
    source = Path("verified", VEC).read_text()
    module = clients(source)
    path = root / VEC
    if covariant:
        c.project("verified", tree, c.SELECTED)
        c.add_client_result(tree)
        c.add_round_trip(tree, copies=True)
        code = path.read_text() + "\n/*@\n" + inverse(source, True) + "\n@*/\n"
        module = borrowed_view(module)
    else:
        c.fixed_parameters("verified", tree, clients=False)
        code = add_copy(path.read_text(), "Vec", c.PUSH, True)
        # The fixed harness uses the public accessors.
        code = change(code, "self.vf_as_mut_ptr()", "self.as_mut_ptr()")
        code = change(code, "self.buf.vf_capacity()", "self.buf.capacity()")
        code = change(code, section(source, "lem lend_slot<T, A>", "\n}"), inverse(source, False))
        for name in ("round_trip.rs", "reborrow.rs"):
            client = root / name
            client.write_text(change(client.read_text(), "x.push_within_capacity(value)",
                                     "unsafe { x.vf_push_within_capacity(value) }"))
    path.write_text(deferred_push(code, covariant))
    (root / "slot.rs").write_text(add_exact(module, source, covariant))
    with (root / "lib.rs").open("a") as out:
        out.write("\nmod slot;\n")
    if unwind:
        c.import_constant(tree)
    else:
        c.abort_outcomes(tree, ("slot.rs", 6))
        if not covariant:
            c.abort_outcomes(tree, ("raw_vec/mod.rs", 3), ("reborrow.rs", 1), (VEC, 3), ("round_trip.rs", 1))
    c.audit_assumptions(tree)


def rust_mir(tree, args):
    code = c.run("MIR " + tree, ["rustc", "+nightly-2026-09-25", *args.split(), "-Zunpretty=mir",
                                "--crate-type=lib", "lib.rs"], cwd=tree)
    c.check_constant(code)
    return code


def check_mir(tree, args, covariant, unwind):
    # Compare both contract variants with the actual method in the same
    # crate, then rebuild the clients with calls to the public methods.
    mir = rust_mir(tree, args)
    for ty, (_, names) in c.SELECTED.items():
        for fn in names:
            def blocks(name):
                head = rf"^fn (?:raw_vec|vec)::<impl at [^\n]+>::{name}\(_1: &(?:mut )?{ty}<"
                return re.findall(head + r".*?^}", mir, re.M | re.S)

            public = blocks(fn)
            c.require(len(public) == (1 if fn in (c.POP, c.PUSH) else 2), "Missing MIR for " + fn)
            if covariant or fn == c.PUSH:
                copies = [b.replace("::vf_", "::") for b in blocks("vf_" + fn)]
                c.require(public == copies, "Review copy of " + fn)
            if fn == c.PUSH:
                delayed = [b.replace("::deferred_push(", "::push_within_capacity(").replace("::vf_", "::")
                           for b in blocks("deferred_push")]
                c.require(delayed == public, "Deferred contract changed push MIR")

    reference = tree + "_public"
    shutil.copytree(tree, reference)
    path = Path(reference, "slot.rs")
    src = path.read_text()
    call = "unsafe { x.deferred_push(value) }"
    c.require(src.count(call) == 2, "Review the two callers")
    src = src.replace(call, "x.push_within_capacity(value)")
    src = change(src, "unsafe { x.vf_push_within_capacity(value) }", "x.push_within_capacity(value)")
    if covariant:
        pop = "unsafe { x.vf_pop() }"
        c.require(src.count(pop) == 3, "Review the three pop callers")
        src = src.replace(pop, "x.pop()")
    traits = unwind and not covariant
    if traits:
        src += "\n" + (HERE / "deferred_traits.rs").read_text()
    path.write_text(src)
    plain = rust_mir(reference, args)
    chain = ("acquire", "issue", "receive", "resume_loan") + (("pass_child",) if covariant else ())
    for fn in (*chain, "reuse"):
        body = section(mir, "fn " + fn + "(", "\n}")
        actual = section(plain, "fn " + fn + "(", "\n}")
        normalized = body.replace("::deferred_push(", "::push_within_capacity(").replace("::vf_pop(", "::pop(")
        c.require(actual == normalized, "Caller MIR changed for " + fn)
        if fn in chain:
            exact = section(mir, "fn exact_" + fn + "(", "\n}")
            # Only change the names of the entry point, its callee and
            # the checked Vec methods. Keep the cleanup blocks intact.
            exact = re.sub(r"\bexact_(?:" + "|".join(chain) + r")\b", lambda m: m[0][6:], exact)
            c.require(actual == exact.replace("::vf_", "::"), "Exact client MIR changed for " + fn)
        if fn == "resume_loan":
            inner = "pass_child" if covariant else "receive"
            c.require(inner + "::<T, A>(" in actual and "::pop(" in actual, "Missing call in resume_loan")
            if unwind:
                response = re.search(r"debug response => (_\d+);", actual)
                drops = re.findall(r"\(cleanup\): \{\s*drop\(([^)]+)\)", actual)
                c.require(response and drops == [response[1]], "Review response cleanup at pop")
        if fn == "pass_child":
            c.require("receive::<T, A>(" in actual, "Missing receive in the covariant adapter")
        if fn == "issue":
            c.require("-> Result<&mut T, T>" in actual and "acquire::<T, A>(" in actual,
                      "Review plain result of issue")
        if fn == "receive":
            c.require("issue::<'_, '_, T, A>(" in actual and "const ZeroSized: Permit<'_, A>" in actual and
                      "core::mem::replace::<T>(" in actual,
                      "Review use of the plain result")
            if unwind:
                c.require(len(re.findall(r"\(cleanup\): \{\s*drop\(", actual)) == 1 and
                          "drop(_3)" in actual, "Review receive cleanup")
        if fn == "reuse":
            c.require("::push_within_capacity(" in actual and "core::mem::replace::<T>(" in actual and
                      "::pop(" in actual, "Missing call in reuse")
            if unwind:
                c.require(len(re.findall(r"\(cleanup\): \{\s*drop\(", actual)) == 2, "Review reuse cleanup")
    print("Both push copies and both proofs of the caller sequence agree with public calls in", tree)
    if traits:
        log = c.run("Rust borrow and Send controls", ["rustc", "+nightly-2026-09-25", *args.split(),
                    "--crate-type=lib", "--cfg", "invalid_slot", "--error-format=short", "--emit=metadata", "lib.rs"],
                    cwd=reference, negative=True)
        for fn, diagnostic in (("overlong", "error: lifetime may not live long enough"),
                               ("wrong_allocator", "error: lifetime may not live long enough"),
                               ("unsendable", "error[E0277]: `T` cannot be sent"),
                               ("overlap", "error[E0499]: cannot borrow"),
                               ("outlive_permit", "error: lifetime may not live long enough"),
                               ("overlap_ref", "error[E0499]: cannot borrow"),
                               ("change_allocator", "error: lifetime may not live long enough")):
            start = src.index("fn " + fn + "<")
            first = src.count("\n", 0, start) + 1
            last = src.count("\n", 0, src.index("\n}", start)) + 1
            c.require(any(re.search(rf"slot.rs:{n}:\d+: " + re.escape(diagnostic), log)
                          for n in range(first, last + 1)), log[-2000:])
        print("Rejected seven Rust mutations of handle, permit and plain reference lifetimes, Send and overlap")


def verify(tree, covariant, unwind):
    stage(tree, covariant, unwind)
    check_mir(tree, c.UNWIND_ARGS if unwind else c.ARGS, covariant, unwind)
    flags = c.UNWIND if unwind else c.ABORT
    cmd = [TOOL, "-skip_specless_fns", "-verbose", "1", *flags, tree + "/lib.rs"]
    log = c.run("VeriFast " + tree, cmd)
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if not unwind:
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            private = covariant or name == c.PUSH
            c.check_body(log, prefix + ("vf_" if private else "") + name, safe=not private)
    c.check_body(log, c.VEC + "deferred_push", safe=False)
    c.check_body(log, "round_trip::" + ("vf_" if covariant else "") + "round_trip", safe=not covariant)
    for fn in ("acquire", "issue", "receive", "reuse", "resume_loan", "exact_resume_loan",
               "Slot_send", "Slot_own_mono", "Permit_own_mono"):
        c.check_body(log, "slot::" + fn, safe=True)
    for fn in ("vec::defer_slot", "slot::end_child", "slot::transfer_slot",
               "slot::exact_acquire", "slot::exact_issue", "slot::exact_receive"):
        c.check_body(log, fn, safe=False)
    if covariant:
        for fn in ("from_borrow", "pass_child", "exact_pass_child"):
            c.check_body(log, "slot::" + fn, safe=False)
        for fn in ("Loan_send", "Loan_own_mono"):
            c.check_body(log, "slot::" + fn, safe=True)
    else:
        c.check_body(log, "reborrow::safe_reborrow", safe=True)
    print(tree, "checked both push bodies, pop, nine accessors, loan inverse, safe reuse and exact results")
    print(tree, log.strip().splitlines()[-1])


def mutations(tree):
    def reject(case):
        label, file, old, new, fn, diagnostic, location = case
        shutil.copytree(tree, label)
        path = Path(label, file)
        path.write_text(change(path.read_text(), old, new))
        cmd = [TOOL, "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"]
        log = c.run(label, cmd, negative=True)
        error = next((line for line in log.splitlines() if ": error:" in line), "")
        prototype = label in ("missing_permit", "missing_reserve", "unwind_child")
        event = (f"Function '{fn}': Function prototype implementation check" if prototype
                 else f"Verifying function '{fn}'")
        c.require(diagnostic in error and location in log and ": note: " + event in log,
                  log[-3000:])
        print(label, error[:300])

    shorten = "            //@ full_borrow_mono('a, 'k, full_borrow_content_at_lft(storage, t, s.ptr));"
    convert = "full_borrow_at_lft_to_full_borrow('a, storage, t, s.ptr);"
    move = "            let original = core::mem::replace(s, replacement);"
    handoff = "        //@ defer_slot(k, currentThread, self, id, p, n);"
    split = """close [q/2]saved(k);
    open_full_borrow_strong_(k, receiver);
    open [q/2]saved(k);"""
    response = "            //@ open <returned::Returned<T, std::option::Option<T>>>.own(currentThread, response);"
    cases = (
        ("whole_lifetime", "slot.rs", shorten, "            //@ " + convert + "\n" + shorten,
         "slot::issue", "Cannot prove lifetime_inclusion(lft_of('a_typeid), storage)", convert),
        ("missing_permit", "slot.rs", "open <Permit<'k, A>>.own(_t, permit);", "",
         "slot::issue", "Cannot prove lifetime_inclusion(lft_of('k_typeid), lft_of_type(A_typeid))",
         "lifetime_inclusion('k, lft_of_type::<A>()) == true &*&"),
        ("extend_permit", "slot.rs", "close <Permit<'k, A>>.own(t, permit);", "close <Permit<'a, A>>.own(t, permit);",
         "slot::receive", "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of_type(A_typeid))",
         "close <Permit<'a, A>>.own(t, permit);"),
        ("skip_conversion", "slot.rs", "full_borrow_at_lft_to_full_borrow('k, storage, t, s.ptr);", "assert true;",
         "slot::issue", "No matching heap chunks: full_borrow(lft_of('k_typeid)",
         "full_borrow('k, <T>.full_borrow_content(t, s))"),
        ("duplicate_ref", "slot.rs", "open_full_borrow_content(t, ptr);", "open_full_borrow(1/4, func_lft, cell);",
         "slot::receive", "No matching heap chunks: full_borrow(func_lft,", "open_full_borrow(1/4, func_lft, cell);"),
        ("early_parent", "slot.rs", move, "            //@ open_full_borrow(q, 'a, receiver);\n" + move,
         "slot::reuse", "No matching heap chunks: full_borrow(lft_of('a_typeid), receiver)", "open_full_borrow(q, 'a, receiver)"),
        ("missing_child", "slot.rs", "open_lifetime_intersection_token(q, func_lft, k);", "assert true;",
         "slot::reuse", "No matching heap chunks: [q]lifetime_token(lifetime_intersection(", "end_child('a, local, receiver, q)"),
        ("missing_reserve", "slot.rs", split, "open_full_borrow_strong_(k, receiver);",
         "slot::resume_loan", "No matching heap chunks: [(_q_a * 1/2)]lifetime_token(lifetime_intersection(",
         "[q/2]lifetime_token(k) &*& close_full_borrow_token_strong_(k, receiver, q/2)"),
        ("unwind_child", "slot.rs", "\n        [q/2]lifetime_token(k) &*&\n", "\n",
         "slot::resume_loan", "No matching heap chunks: [_q_a]lifetime_token(lifetime_intersection(",
         "end_child('a, local, receiver, _q_a);"),
        ("skip_resume", "slot.rs", "\n    //@ end_child('a, local, receiver, q);", "",
         "slot::resume_loan", "No matching heap chunks: [q]lifetime_token(lft_of('a_typeid))",
         "ens thread_token(currentThread) &*& [q]lifetime_token('a)"),
        ("lost_response", "slot.rs", "close <returned::Returned<T, std::option::Option<T>>>.own(t, response);",
         "assert true;", "slot::resume_loan", "No matching heap chunks: own(returned::Returned_type_info(",
         "*to_drop |-> ?v &*& <T>.own(t, v)"),
        ("swap_inputs", "slot.rs", "exact_pass_child(x, pair.original, pair.popped)",
         "exact_pass_child(x, pair.popped, pair.original)", "slot::exact_resume_loan",
         "Cannot prove get_returned::Returned_original(result0) = value", "result.original == value &*& result.popped"),
        ("skip_pop", "slot.rs", "let popped = unsafe { x.vf_pop() };\n" + response, "let popped = None;\n" + response,
         "slot::exact_resume_loan", "No matching heap chunks: [_]vec::Vec<T, A>(currentThread, w, id, p, cap, n)",
         "open Vec(currentThread, final_vec, id, p, cap, n);"),
        ("stale_record", "slot.rs", "ghost_cell_mutate(key, next);", "assert true;",
         "slot::exact_receive", "Cannot prove item == replacement", "close round_trip::tracked_slot::<T>"),
        ("stale_slot", "slot.rs", "assert points_to_at_lft(id.lft, ptr, next);",
         "assert points_to_at_lft(id.lft, ptr, value);", "slot::exact_receive", "Cannot prove item0 == value",
         "assert points_to_at_lft(id.lft, ptr, value);"),
        ("retain_header", VEC, handoff, handoff + "\n        //@ assert *self |-> _;", c.VEC + "deferred_push",
         "No matching heap chunks: points_to_<vec::Vec<T, A>>(self, _)", "assert *self |-> _;"),
        ("missing_send", "slot.rs", "Send::send(t0, t1, value);", "", "slot::transfer_slot",
         "No matching heap chunks: own(T_typeid)(t1,", "pred after() = <T>.own(t1, value);"),
    )
    with ThreadPoolExecutor(max_workers=int(os.environ.get("VF_VEC_JOBS", "2"))) as pool:
        list(pool.map(reject, cases))


def main():
    # Also stage the standard comparison inputs. The following four
    # VeriFast commands all use fresh trees without the ordinary assumption.
    c.prepare()
    print("Staging the deferred checks without -allow_assume")
    # Prove the scalar helper before importing it in either unwind build.
    # Run the two unwind stages sequentially as they share maximum.rsspec.
    with ThreadPoolExecutor(max_workers=2) as pool:
        other = pool.submit(verify, "ordinary_abort", False, False)
        verify("covariant_abort", True, False)
        other.result()
    verify("ordinary_unwind", False, True)
    verify("covariant_unwind", True, True)
    mutations("covariant_unwind")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        main()
        os.chdir(c.HERE)
