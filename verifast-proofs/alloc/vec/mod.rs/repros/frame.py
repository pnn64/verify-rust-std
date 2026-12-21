"""Prove the two production bodies with at most one element slot in their preconditions."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import resource
import shutil
import tempfile
import time

import check as c
from functional import GHOST
from indexed import change
from repros import field, refs

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT = "round_trip.rs"
VF = [refs.VF, "-skip_specless_fns"]
CALL = "vf_round_trip/*@::<&'a mut T, A, 'r>@*/(&mut *x, value, replacement)"


def span(code, begin, end, insert):
    i = code.index(begin)
    j = code.index(end, i)
    return code[:i] + insert + code[j:]


ONE = "if n == cap { 0 } else { 1 }"


def push(code):
    # The old initialized list is no longer available for proving either
    # the byte bound or alignment. Use the allocation bound and a list
    # of n Boolean values for the induction on the offset.
    code = change(
        code,
        "//@ Vec_inv();",
        """//@ Vec_inv2();
        /*@
        if std::mem::size_of::<T>() != 0 {
            let sz = std::mem::size_of::<T>();
            std::alloc::Layout_inv(Layout::new::<T>());
            div_rem_nonneg(isize::MAX, sz);
            mul_mono_l(n, isize::MAX / sz, sz);
        }
        @*/""",
    )
    code = change(code, "ens thread_token(currentThread)", "ens 0 <= n &*& thread_token(currentThread)")
    for old in ("?xs", "xs"):
        line = f"        array_at_lft(id.lft, p, n, {old}) &*& foreach(xs, own(currentThread)) &*&\n"
        c.require(code.count(line) == (1 if old == "?xs" else 2), "Review push prefix")
        code = code.replace(line, "")
    code = (
        code.replace("cap - (n + 1), tail(spare)", "0, tail(spare)")
        .replace("cap - n, ?spare", ONE + ", ?spare")
        .replace("cap - n, spare) &*&", ONE + ", spare) &*&")
    )
    code = change(
        code, "open array_at_lft_(id.lft, p + n, cap - n, spare);", "open array_at_lft_(id.lft, p + n, 1, spare);"
    )
    return change(code, "aligned_offset(xs,", "aligned_offset(repeat(nat_of_int(n), false),")


def pop(code):
    # Empty needs only the header. On the other branch final_input
    # supplies the last initialized cell and its unique owner.
    code = change(code, "//@ Vec_inv();", "//@ Vec_inv2();")
    code = change(
        code,
        "                //@ assert index * std::mem::size_of::<T>() <= isize::MAX;",
        """                /*@
                if std::mem::size_of::<T>() != 0 {
                    let sz = std::mem::size_of::<T>();
                    std::alloc::Layout_inv(Layout::new::<T>());
                    div_rem_nonneg(isize::MAX, sz);
                    mul_mono_l(index, isize::MAX / sz, sz);
                }
                @*/
                //@ assert index * std::mem::size_of::<T>() <= isize::MAX;""",
    )
    code = span(
        code,
        "        array_at_lft(id.lft, p, n, ?xs)",
        "    @*/",
        """        final_input(currentThread, id.lft, p, n, ?xs);
""",
    )
    code = span(
        code,
        "            w == v &*& result",
        "        };",
        """            w == v &*& result == Option::None &*& Vec(currentThread, w, id, p, cap, 0)
        } else {
            Vec(currentThread, w, id, p, cap, n - 1) &*&
            points_to_at_lft_(id.lft, p + (n - 1), some(head(xs))) &*&
            result == Option::Some(head(xs)) &*& <T>.own(currentThread, head(xs))
""",
    )
    code = span(
        code,
        "        array_at_lft(id.lft, p, n, xs)",
        "        ref_readonly_end_token(?header",
        """        final_input(currentThread, id.lft, p, n, xs) &*&
""",
    )
    code = change(
        code,
        "if self.len == 0 {\n",
        "if self.len == 0 {\n            //@ open final_input(currentThread, id.lft, p, n, xs);\n",
    )
    code = span(
        code,
        "                //@ array_at_lft_split(p, n - 1);",
        "                //@ points_to_at_lft_inv",
        """                //@ open final_input(currentThread, id.lft, p, n, xs);
""",
    )
    return change(code, "                //@ close array_at_lft_(id.lft, p + (n - 1), cap - (n - 1), _);\n", "")


def trip(code):
    # Retain the actual tracked loan, but suspend only the header and
    # the zero-length suffix after the single slot during replacement.
    code = span(
        code,
        "pred_ctor saved_vec",
        "@*/",
        """pred_ctor saved_vec<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: std::alloc::alloc_id_t,
                         p: *T, cap: usize, n: usize, tail_: list<option<T>>)() =
    *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*&
    array_at_lft_(id.lft, p + (n + 1), 0, tail_);
""",
    )
    for old in ("?xs", "xs"):
        code = change(code, f"    array_at_lft(id.lft, p, n, {old}) &*& foreach(xs, own(currentThread)) &*&\n", "")
    code = code.replace("p + n, cap - n,", "p + n, " + ONE + ",")
    code = span(code, "    array_at_lft(id.lft, p, len, ?prefix)", "    [?h]vec::struct_Vec_padding", "")
    code = change(code, "prefix == xs &*& rest == spare", "array_at_lft_(id.lft, p + n, " + ONE + ", spare)")
    code = change(
        code,
        " prefix == append(xs, [replacement]) &*& rest == tail(spare) &*&",
        """\n        vec::final_input(currentThread, id.lft, p, n + 1, [replacement]) &*&
        array_at_lft_(id.lft, p + (n + 1), 0, tail(spare)) &*&""",
    )
    code = code.replace("cap, n, xs, tail(spare)", "cap, n, tail(spare)")
    code = span(
        code,
        "            //@ close array_at_lft(id.lft, p + (n + 1)",
        "            let popped =",
        """            //@ close vec::final_input(t, id.lft, p, n + 1, [next]);
""",
    )
    code = span(
        code,
        "            //@ nth_append_r(xs",
        "            Returned { original, popped }",
        """            //@ close array_at_lft_(id.lft, p + n, 1, cons(some(next), tail(spare)));
""",
    )
    return code


def method_range(code, name):
    start = code.index("    pub(crate) unsafe fn vf_" + name + ("(" if name == c.POP else "<"))
    return start, code.index("\n    } }", start)


def final_input(code):
    return change(
        code,
        "pred Vec<T, A>(",
        """pred final_input<T>(t: thread_id_t, k: lifetime_t, p: *T, n: usize, xs: list<T>) =
    if n == 0 { xs == nil } else {
        points_to_at_lft(k, p + (n - 1), ?last) &*& <T>.own(t, last) &*& xs == [last]
    };

pred Vec<T, A>(""",
    )


def install(tree):
    for file in (VEC, CLIENT):
        path = tree / file
        old = path.read_text()
        code = old
        if file == VEC:
            for name, edit in ((c.PUSH, push), (c.POP, pop)):
                i, j = method_range(code, name)
                code = code[:i] + edit(code[i:j]) + code[j:]
            code = final_input(code)
        else:
            code = trip(code)
        c.require(GHOST.sub("", old).split() == GHOST.sub("", code).split(), "Executable change")
        path.write_text(code)


def prepare():
    c.prepare()
    root = Path("body_proof")
    # The main suite keeps its full-vector loan clients. This separate
    # projection includes only the one-slot round trip and its caller.
    for tree in (root, Path("body_original")):
        path = tree / "lib.rs"
        path.write_text(change(path.read_text(), "mod loans;", ""))
    install(root)
    raw = (HERE / "transport_raw.rs").read_text()
    i = raw.index("lem move_spare<")
    helper = raw[i : raw.index("\n}", i) + 2]
    raw = "// Appended to the covariant raw_vec module by frame.sh.\n/*@\n" + helper + "\n@*/\n"
    layout = (HERE / "refs_layout.rs").read_text()
    client = (HERE / "frame_client.rs").read_text()
    args = "<'a, 'b, T>"
    c.require(
        layout.count(f"same_layout::{refs.TYPES}/*@::{refs.TYPES}@*/()") == 1
        and client.count(f"refs_match::{args}/*@::{args}@*/()") == 1,
        "Review layout arguments",
    )
    # Recover exactly what this function yields on unwind, including
    # the partial read-only loans and the post-decrement header.
    c.require(client.count("on_unwind_ens ") == 1, "Review frame unwind clause")
    unwind = client.split("on_unwind_ens ")[1].split(";\n@*/", 1)[0]
    client = change(client, "RECOVER_OUT", unwind.replace("currentThread", "t"))
    for module, text in ((RAW, raw), (VEC, (HERE / "frame_vec.rs").read_text()), (CLIENT, layout + "\n" + client)):
        with (root / module).open("a") as out:
            out.write("\n" + text)
    shutil.copytree(root, "body_unwind")


def verify(tree, flags):
    c.audit_assumptions(tree)
    log = c.run("VeriFast " + tree, [*VF, *flags, "-verbose", "1", tree + "/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if tree == "body_proof":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + "vf_" + name, safe=False)
    for name in refs.LAYOUT:
        c.check_body(log, "round_trip::" + name, safe=True)
    for name in (
        "raw_vec::move_spare",
        "vec::restore_header",
        "vec::move_header",
        "vec::prepare_slot",
        "vec::return_slot",
        "round_trip::vf_round_trip",
        "round_trip::via_frame",
        "round_trip::recover_frame",
    ):
        c.check_body(log, name, safe=False)
    print("Selected both target bodies, nine accessors, layout prototypes, round trip and recovery in", tree)
    print(log.strip().splitlines()[-1])


def mir(case):
    tree, args = case
    c.mir(tree, args, copies=True)
    cmd = ["rustc", "+nightly-2026-09-25", *args.split(), "-Zunpretty=mir", "--crate-type=lib", "lib.rs"]
    private = c.run("Frame caller " + tree, cmd, cwd=tree)
    public = tree + "_public"
    c.mutate_ghost(tree, public, CLIENT, (CALL, CALL[3:]))
    direct = c.run("Public calls " + tree, cmd, cwd=public)
    for name in (*refs.LAYOUT, "via_frame"):
        body = field.mir_function(private, name)
        c.require(
            body.replace("vf_round_trip::", "round_trip::") == field.mir_function(direct, name)
            and "drop(" not in body
            and "cleanup" not in body,
            "Review frame MIR for " + name,
        )
    steps = (
        "refs_match::",
        "switchInt(",
        "&raw const (*_1);",
        "read::<Vec<&mut T, A>>(",
        "write::<Vec<&mut T, A>>(copy _2,",
        "= &mut (*_2);",
        "vf_round_trip::<&mut T, A>(",
    )
    c.require(
        all(body.count(step) == 1 for step in steps)
        and [body.index(step) for step in steps] == sorted(body.index(step) for step in steps),
        body,
    )
    code = c.run("Optimized frame " + tree, [*cmd, "-Copt-level=3"], cwd=public)
    guard = field.mir_function(code, "refs_match")
    c.require(guard.partition("bb0: {")[2].split() == ["_0", "=", "const", "true;", "return;", "}", "}"], guard)
    client = field.mir_function(code, "via_frame")
    # Check the whole optimized caller, omitting only storage markers.
    # This leaves one header move and one public call, with no loop.
    lines = [
        line.strip()
        for line in client[client.index("    bb0: {") :].splitlines()
        if line.strip() and not line.strip().startswith(("StorageLive(", "StorageDead("))
    ]
    unwind = "continue" if args == c.UNWIND_ARGS else "unreachable"
    c.require(
        lines
        == [
            "bb0: {",
            "_5 = copy (*_1);",
            "(*_2) = copy _5;",
            "_6 = &mut (*_2);",
            "_0 = round_trip::<&mut T, A>(move _6, move _3, move _4) -> [return: bb1, unwind " + unwind + "];",
            "}",
            "bb1: {",
            "return;",
            "}",
            "}",
        ],
        client,
    )
    print("Matched the public path and checked the complete optimized caller", tree)


def bound():
    c.mutate_ghost("body_unwind", "bound", CLIENT, ("via_frame<'a, 'b: 'a,", "via_frame<'a, 'b,"))
    log = c.run(
        "Missing lifetime bound",
        ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib", "--emit=metadata", "lib.rs"],
        cwd="bound",
        negative=True,
    )
    c.require(
        "error: lifetime may not live long enough" in log
        and "--> round_trip.rs:" in log
        and "`'b` must outlive `'a`" in log,
        log[-1000:],
    )


def controls():
    # Keep the nine executable mutations from the main suite. Save the
    # already computed base for the wrong-result check so it cannot fail
    # first on the unwind contract of an extra accessor call.
    reasons = {
        "decrement": "Cannot prove get_vec::Vec_len(v) <",
        "read": "No matching heap chunks: [_]points_to<T>(",
        "none": " = std::option::Option::Some(head(xs))",
        "empty": "Potential arithmetic underflow",
        "capacity": "Cannot prove n < cap.",
        "write": "is not an instance of constructor 'none'",
        "increment": "Potential arithmetic overflow",
        "slot": "Pointer may be out of bounds",
        "reference": " = std::result::Result::Ok(ptr_add_(p, n, T_typeid))",
    }
    for method, label, old, new, _, _ in c.CASES:
        if label == "reference":
            changes = [
                (
                    "let end = unsafe { self.vf_as_mut_ptr().add(self.len) };",
                    "let base = unsafe { self.vf_as_mut_ptr() }; let end = unsafe { base.add(self.len) };",
                ),
                (old, "&mut *base"),
            ]
        else:
            changes = [
                (old.replace(".capacity()", ".vf_capacity()"), new.replace(".capacity()", ".vf_capacity()"))
            ]
        yield label, method, changes, reasons[label]
    yield "other", c.PUSH, [
        ("self.vf_as_mut_ptr().add(self.len)", "self.vf_as_mut_ptr().add(0)")
    ], "No matching heap chunks: [_]points_to_at_lft_<T>("
    at = "//@ assert n < cap;"
    for name, claim, diagnostic in (
        ("prefix", "array_at_lft(id.lft, p, n, ?xs)", "No matching heap chunks: array_at_lft<T>("),
        ("tail", "array_at_lft_(id.lft, p + n, cap - n, _)", "No matching heap chunks: array_at_lft_<T>("),
        (
            "zst",
            "std::mem::size_of::<T>() != 0 || n + 1 < usize::MAX",
            "Cannot prove !(sizeof(T_typeid) = 0) || (n + 1) < 18446744073709551615.",
        ),
    ):
        yield name, c.PUSH, [(at, at + "\n        //@ assert " + claim + ";")], diagnostic
    yield "maxpop", c.POP, [
        ("self.len -= 1;", "//@ assert n < usize::MAX;\n            self.len -= 1;")
    ], "Cannot prove n < 18446744073709551615."

    at = "//@ assert *x |-> ?retired;"
    for name, old, new, diagnostic in (
        (
            "wrong_header",
            "//@ assert vec::struct_Vec_padding::<&'a mut T, A>(x);",
            "//@ assert vec::struct_Vec_padding::<&'b mut T, A>(x);",
            "No matching heap chunks: vec::struct_Vec_padding<&'b mut T, A>(x)",
        ),
        (
            "second",
            at,
            at + "\n    //@ assert Vec(t, v, id, p, cap, n);",
            "No matching heap chunks: vec::Vec<&'b mut T, A>",
        ),
        (
            "foreign",
            at,
            at + "\n    //@ assert array_at_lft(id.lft, p as * &'a mut T, n, _);",
            "No matching heap chunks: array_at_lft<&'a mut T>",
        ),
        (
            "repay",
            "//@ vec::return_slot::<&'b mut T, &'a mut T>(id.lft, p, n, cap);",
            "",
            "No matching heap chunks: array_at_lft_<&'b mut T>",
        ),
        (
            "loan",
            "//@ vec::prepare_slot::<&'b mut T, &'a mut T>(id.lft, p, n, cap);",
            "",
            "No matching heap chunks: array_at_lft_<&'a mut T>",
        ),
        (
            "arguments",
            CALL,
            CALL.replace("value, replacement", "replacement, value"),
            "No matching heap chunks: vec::final_input<&'a mut T>",
        ),
    ):
        yield name, "via_frame", [(old, new)], diagnostic
    for name, step, diagnostic in (
        ("restore", "vec::restore_header(header, 1/2, temp);", "points_to<raw_vec::RawVec<&'a mut T, A>>"),
        (
            "readback",
            "open vec::final_input(t, id.lft, base, n + 1, [replacement]);",
            "No matching heap chunks: [_]points_to_at_lft<&'a mut T>",
        ),
        (
            "panic_owner",
            "vec::move_header::<&'a mut T, &'b mut T, A>(t, retired, v);",
            "No matching heap chunks: vec::Vec<&'b mut T, A>",
        ),
    ):
        yield name, "recover_frame", [(step, "")], diagnostic


def reject(case):
    name, fn, changes, reason = case
    root = Path(name)
    shutil.copytree("body_unwind", root)
    method = fn in (c.POP, c.PUSH)
    path = root / (VEC if method else CLIENT)
    code = path.read_text()
    if method:
        start, end = method_range(code, fn)
    else:
        split = code.index("lem recover_frame<")
        start, end = (code.index("unsafe fn via_frame<"), split) if fn == "via_frame" else (split, len(code))
    portion = code[start:end]
    for old, new in changes:
        portion = change(portion, old, new)
    path.write_text(code[:start] + portion + code[end:])
    c.audit_assumptions(name)
    log = c.run(name, [*VF, *c.UNWIND, name + "/lib.rs"], negative=True)
    refs.failure(log, (c.VEC + "vf_" if method else "round_trip::") + fn, reason)


def main():
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        prepare()
        verify("body_proof", c.ABORT)
        c.import_constant("body_unwind")
        verify("body_unwind", c.UNWIND)
        modes = (("body_proof", c.ARGS), ("body_unwind", c.UNWIND_ARGS))
        with ThreadPoolExecutor(int(os.environ.get("VF_VEC_JOBS", "2"))) as pool:
            jobs = [pool.submit(check, mode) for mode in modes for check in (mir, field.refine)]
            jobs.append(pool.submit(bound))
            jobs.extend(pool.submit(reject, case) for case in controls())
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"One-slot checks, {len(list(controls()))} VeriFast controls and one rustc rejection passed in "
        f"{time.monotonic()-start:.1f}s, peak child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
