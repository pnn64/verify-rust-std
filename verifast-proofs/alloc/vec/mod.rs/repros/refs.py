"""Check an explicit, linear-time lifetime change for Vec<&mut T, A>."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import resource
import shutil
import tempfile
import time

import check as c
from repros import closed, field

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT = "round_trip.rs"
CALL = "vf_round_trip(&mut *x, value, replacement)"
SHIFT = "    unsafe { crate::vec::shift/*@::<'a, 'b, T, A>@*/(x) };"
VF = str(closed.BIN / "verifast")
SLOTS = ("retype", "shorten_one", "at", "shorten_all")
LAYOUT = ("same_layout", "refs_match")
TYPES = "<&'a mut T, &'b mut T>"
REGION = "lifetime_inclusion('a, 'b) == true"
MISSING_REGION = "Cannot prove lifetime_inclusion(lft_of('a_typeid), lft_of('b_typeid))"
BORROW = "No matching heap chunks: full_borrow(lft_of('a_typeid)"


def prepare():
    c.prepare()
    # Share the list mapping and the exact per-entry permission with
    # regions.rs. Include neither of its slot proofs in the new proof.
    regions = (HERE / "regions.rs").read_text()
    start, end = "pred_ctor exclusive", "lem shorten_prefix"
    c.require(regions.count(start) == regions.count(end) == 1, "Review reference predicates")
    definitions = regions[regions.index(start):regions.index(end)]
    slots = "/*@\n" + definitions + "@*/\n\n" + (HERE / "refs_slots.rs").read_text()
    # Carry only the spare-storage lemma across from the generic proof.
    raw = (HERE / "transport_raw.rs").read_text()
    c.require(raw.count("lem move_spare<") == 1, "Review spare conversion")
    begin = raw.index("lem move_spare<")
    spare = raw[begin:raw.index("\n}", begin) + 2]
    raw_helpers = "// Appended to the covariant raw_vec module by refs.sh.\n/*@\n" + spare + "\n@*/\n"
    layout = (HERE / "refs_layout.rs").read_text()
    client = (HERE / "refs_client.rs").read_text()
    # The compiler erases lifetime arguments from MIR. Check the names
    # at both call sites before passing the files to either tool.
    args = "<'a, 'b, T>"
    c.require(layout.count(f"same_layout::{TYPES}/*@::{TYPES}@*/()") == 1 and
              client.count(f"refs_match::{args}/*@::{args}@*/()") == 1, "Review layout arguments")
    root = Path("body_proof")
    for module, text in (
        (RAW, raw_helpers + (HERE / "refs_raw.rs").read_text()),
        (VEC, "// Appended to the covariant vec module by refs.sh.\n" + slots + "\n" + (HERE / "refs_vec.rs").read_text()),
        (CLIENT, layout + "\n" + client),
    ):
        with (root / module).open("a") as out:
            out.write("\n" + text)
    shutil.copytree(root, "body_unwind")
    Path("body_unwind/loans.rs").write_text((c.HERE / "loans.rs").read_text())
    return "#![no_std]\n" + slots + "\n" + layout


def verify(tree, flags):
    c.audit_assumptions(tree)
    log = c.run("VeriFast " + tree, [VF, "-skip_specless_fns", *flags, "-verbose", "1", tree + "/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if tree == "body_proof":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + "vf_" + name, safe=False)
    for name in LAYOUT:
        c.check_body(log, "round_trip::" + name, safe=True)
    for name in (*SLOTS, "source_owners", "shift"):
        c.check_body(log, "vec::" + name, safe=False)
    for name in ("raw_vec::start_of_slots", "raw_vec::move_spare", "round_trip::after_refs",
                 "round_trip::vf_round_trip"):
        c.check_body(log, name, safe=False)
    print("Selected both targets, nine accessors, layout prototypes, conversion and round trip in", tree)
    print(log.strip().splitlines()[-1])


def mir(case):
    tree, args = case
    c.mir(tree, args, copies=True)
    cmd = ["rustc", "+nightly-2026-09-25", *args.split(), "-Zunpretty=mir", "--crate-type=lib", "lib.rs"]
    private = c.run("Reference client " + tree, cmd, cwd=tree)
    public = tree + "_public"
    c.mutate_ghost(tree, public, CLIENT, (CALL, CALL[3:]))
    direct = c.run("Public calls " + tree, cmd, cwd=public)
    # Check the ordering of raw accesses independently of the contracts.
    paths = {
        "start_of_slots": ("NonNull::<u8>::as_ptr(", "as *mut U (PtrToPtr)"),
        "retype": ("as *mut V (PtrToPtr)",),
        "at": ("impl *mut U>::add(",),
        "shorten_one": ("impl *mut &mut T>::read(", "retype::<&mut T, &mut T>(", "write::<&mut T>("),
        "shorten_all": ("switchInt(", "at::<&mut T>(", "shorten_one::", "AddWithOverflow("),
        "shift": ("start_of_slots::<&mut T, A>(", "retype::<&mut T, &mut T>(", "shorten_all::"),
        "same_layout": ("size_of::<U>(", "size_of::<V>(", "align_of::<U>(", "align_of::<V>("),
        "refs_match": ("same_layout::<&mut T, &mut T>(",),
        "after_refs": ("ManuallyDrop::<Vec<&mut T, A>>::new(", "as DerefMut>::deref_mut(",
                       "refs_match::", "read::<Vec<&mut T, A>>(", "switchInt(",
                       "Option::<Vec<&mut T, A>>::Some(", "write::<Vec<&mut T, A>>(copy _2,", "shift::",
                       "= &mut (*_2);", "vf_round_trip::<&mut T, A>(", "Option::<Vec<&mut T, A>>::None"),
    }
    for name, steps in paths.items():
        block = field.mir_function(private, name)
        c.require(block.replace("vf_round_trip::", "round_trip::") == field.mir_function(direct, name),
                  "Public MIR differs for " + name)
        c.require("drop(" not in block and "cleanup" not in block and
                  all(block.count(step) == 1 for step in steps) and
                  [block.index(step) for step in steps] == sorted(block.index(step) for step in steps),
                  "Review moves and cleanup for " + name + "\n" + block)
    print("Matched public MIR and checked both branches, slot accesses and cleanup in", tree)
    optimized(public, args, expected=True)
    if tree == "body_unwind":
        # Compiler-only control. Change the actual second type to a
        # slice reference. No ghost annotations enter this compilation.
        c.mutate_ghost(public, "wide", CLIENT,
                       ("same_layout::" + TYPES, "same_layout::<&'a mut T, &'b mut [T]>"))
        optimized("wide", args, expected=False)


def optimized(tree, args, *, expected):
    cmd = ["rustc", "+nightly-2026-09-25", *args.split(), "-Copt-level=3",
           "-Zunpretty=mir", "--crate-type=lib", "lib.rs"]
    code = c.run("Optimized layout " + tree, cmd, cwd=tree)
    guard = field.mir_function(code, "refs_match")
    client = field.mir_function(code, "after_refs")
    # Require exactly a constant assignment and return in the generic
    # layout function, and inspect its use in the actual optimized client.
    literal = str(expected).lower()
    body = guard.partition("bb0: {")[2].split()
    c.require(body == ["_0", "=", "const", literal + ";", "return;", "}", "}"], guard)
    c.require(f"debug compatible => const {literal};" in client and "drop(" not in client and
              "cleanup" not in client and " = refs_match::" not in client, client)
    some = " = Option::<Vec<&mut T, A>>::Some("
    none = " = Option::<Vec<&mut T, A>>::None;"
    write = "(*_2) = copy _1;"
    trip = " = round_trip::<&mut T, A>("
    if expected:
        c.require(some not in client and all(client.count(item) == 1 for item in (none, write, trip)) and
                  client.index(write) < client.index(trip), client)
    else:
        c.require(client.count(some + "copy _1);") == 1 and all(item not in client for item in (none, write, trip)),
                  client)
    print("Generic reference layout reduced to", literal, "in", tree)


def bound():
    c.mutate_ghost("body_unwind", "bound", CLIENT, ("after_refs<'a, 'b: 'a,", "after_refs<'a, 'b,"))
    log = c.run("Missing Rust lifetime bound",
                ["rustc", "+nightly-2026-09-25", *c.UNWIND_ARGS.split(), "--crate-type=lib",
                 "--emit=metadata", "lib.rs"], cwd="bound", negative=True)
    c.require("error: lifetime may not live long enough" in log and "--> round_trip.rs:" in log and
              "`'b` must outlive `'a`" in log, log[-1200:])


def failure(log, fn, reason):
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require(reason in error and f": note: Verifying function '{fn}'" in log,
              f"Expected {reason!r} in {fn}\n{error[:500]}\n{log[-900:]}")
    print(error[:320])


def slot_controls():
    own = "//@ close_ref_mut_own::<'a, T>(currentThread, short);"
    init = "let mut i = 0;"
    source = "            close_ref_mut_own::<'b, T>(t, p);"
    layout = "sizeof(U_typeid) = sizeof(V_typeid) && alignof(U_typeid) = alignof(V_typeid)"
    named = "sizeof(ref_mut_typeid('a_typeid, T_typeid)) = sizeof(ref_mut_typeid('b_typeid, T_typeid))"
    return (
        ("wrong_size", "same_layout", "core::mem::size_of::<V>()", "core::mem::size_of::<U>()", layout),
        ("wrong_align", "same_layout", "core::mem::align_of::<V>()", "core::mem::align_of::<U>()", layout),
        ("erased", "refs_match", f"/*@::{TYPES}@*/", "", named),
        ("same_lifetime", "refs_match", f"/*@::{TYPES}@*/", "/*@::<&'a mut T, &'a mut T>@*/", named),
        ("full_again", "source_owners", source,
         source + "\n            assert full_borrow('b, <T>.full_borrow_content(t, p));",
         "No matching heap chunks: full_borrow(lft_of('b_typeid)"),
        ("missing_owner", "source_owners", source, "", "No matching heap chunks: own(ref_mut_typeid('b_typeid"),
        ("missing_tail", "source_owners", "            source_owners::<'b, T>(t, rest);", "",
         "No matching heap chunks: foreach<&'b mut T>"),
        ("subtype", "shorten_one", own, own + "\n    //@ assert is_subtype_of::<&'b mut T, &'a mut T>() == true;",
         "Cannot prove is_subtype_of(ref_mut_typeid('b_typeid, T_typeid), ref_mut_typeid('a_typeid, T_typeid))"),
        ("address", "shorten_one", own, own + "\n    //@ assert upcast::<&'b mut T, &'a mut T>(old) == old;",
         "Cannot prove upcast(old) = old."),
        ("rewrite", "shorten_one", "unsafe { core::ptr::write(retype/*@::<&'b mut T, &'a mut T>@*/(s), short) };",
         "let _ = short;", "Cannot prove that 'of_u8s_(ref_mut_typeid('a_typeid, T_typeid), bs)'"),
        ("weaken", "shorten_one", "//@ full_borrow_mono('b, 'a, <T>.full_borrow_content(currentThread, old));",
         "", BORROW),
        ("duplicate", "shorten_one", own, own + "\n    " + own, BORROW),
        ("inclusion", "shorten_one", "    " + REGION + " &*&", "", MISSING_REGION),
        ("stride", "shorten_one", "    std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &*&",
         "", "No matching heap chunks: [_]array_at_lft_<u8>(_, s, sizeof(ref_mut_typeid('a_typeid"),
        ("alignment", "shorten_one", "    std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>();",
         "    true;", "Cannot prove %(get_pointer_address(s), alignof(ref_mut_typeid('a_typeid"),
        ("token", "shorten_one", "let long = unsafe { s.read() };",
         "let long = unsafe { s.read() };\n    //@ assert [q]lifetime_token(k);",
         "No matching heap chunks: [q]lifetime_token(k)"),
        ("offset", "shorten_all", "(p, i) };", "(p, 0) };", "No matching heap chunks: points_to_at_lft<&'b mut T>"),
        ("skip", "shorten_all", "unsafe { shorten_one/*@::<'a, 'b, T>@*/(s) };",
         "let _ = s;", "No matching heap chunks: points_to_at_lft<&'a mut T>"),
        ("order", "shorten_all", "append(done, shorter_refs::<'a, 'b, T>(rest))",
         "append(shorter_refs::<'a, 'b, T>(rest), done)", "Cannot prove append(shorter_refs("),
        ("end", "shorten_all", "if i == count {", "if i != count {", "Cannot prove nil == rest"),
        ("zero", "shorten_all", init, init + "\n    //@ assert count == 0;", "Cannot prove count = 0."),
    )


def slots(code):
    flags = [VF, "-rustc_args", c.UNWIND_ARGS]
    Path("slots.rs").write_text(code)
    log = c.run("Isolated slot proofs", [*flags, "-verbose", "1", "slots.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-2000:])
    for name in (*SLOTS, "source_owners", *LAYOUT):
        c.check_body(log, name, safe=name in LAYOUT)
    print(log.strip().splitlines()[-1])
    for name, fn, old, new, reason in slot_controls():
        begin = code.index(("lem " if fn == "source_owners" else "fn ") + fn + "<")
        end = code.index("\n}", begin)
        region = code[begin:end]
        c.require(region.count(old) == 1, "Review mutation " + name)
        path = Path(name + ".rs")
        path.write_text(code[:begin] + region.replace(old, new) + code[end:])
        failure(c.run(name, [*flags, str(path)], negative=True), fn, reason)


def controls():
    client, shift = "round_trip::after_refs", "vec::shift"
    fallback = "return Attempt { source: Some(old), original: value, popped: Some(replacement) };"
    yield ("mismatch", CLIENT, fallback, fallback.replace("value, popped: Some(replacement)",
                                                         "replacement, popped: Some(value)"),
           client, "Cannot prove get_round_trip::Attempt_original(result0) = value.")
    yield ("lost", CLIENT, "result.source == Option::Some(v)", "result.source == Option::None",
           client, "Cannot prove get_round_trip::Attempt_source(result0) = std::option::Option::None.")
    yield ("nospare", CLIENT, "cap - n, old_spare)", "cap - n, nil)", client, "Cannot prove old_spare == nil")
    yield ("twice", CLIENT, "result.source == Option::None &*&",
           "result.source == Option::None &*& Vec(currentThread, v, id, p, cap, n) &*&", client,
           "No matching heap chunks: vec::Vec<&'b mut T, A>(currentThread, v, id, p, cap, n)")
    at = "    //@ close_points_to(x);"
    for label, forbidden, reason in (
        ("empty", "n > 0", "Cannot prove 0 < n."),
        ("nonempty", "n == 0", "Cannot prove n = 0."),
        ("full", "n < cap", "Cannot prove n < cap."),
        ("space", "n == cap", "Cannot prove n = cap."),
    ):
        yield label, CLIENT, at, at + "\n    //@ assert " + forbidden + ";", client, reason
    # Check coverage again *after* transferring both storage regions.
    for label, forbidden in (
        ("positive_full", "n == 0 || n < cap"),
        ("positive_space", "n == 0 || n == cap"),
        ("multiple", "n < 2"),
    ):
        claim = "std::mem::size_of::<&'b mut T>() == 0 || " + forbidden
        reason = "Cannot prove sizeof(ref_mut_typeid('b_typeid, T_typeid)) = 0 || " + forbidden.replace("==", "=")
        yield label, CLIENT, SHIFT, SHIFT + "\n    //@ assert " + claim + ";", client, reason + "."
    yield ("count", VEC, "(src, count) };", "(src, 0) };", shift,
           "No matching heap chunks: array_at_lft<&'b mut T>(_, __result0, 0, _)")
    yield ("tail", VEC, "    //@ raw_vec::move_spare::<&'b mut T, &'a mut T>(id.lft, p + n, cap - n);",
           "", shift, "No matching heap chunks: array_at_lft_<&'a mut T>(")
    yield "shift", CLIENT, SHIFT, "", client, "No matching heap chunks: vec::Vec<&'a mut T, A>("
    yield "old", CLIENT, "    " + REGION + " &*&", "", client, MISSING_REGION
    yield ("inputs", CLIENT, CALL, "vf_round_trip(&mut *x, replacement, value)", client,
           "Cannot prove prefix = append(vec::shorter_refs('a_typeid, 'b_typeid, T_typeid, xs), cons(replacement, nil))")
    prefix = "vec::shorter_refs::<'a, 'b, T>(xs)"
    yield ("before", CLIENT, f"prefix == append({prefix}, [replacement])", "prefix == " + prefix, client,
           "Cannot prove prefix = vec::shorter_refs('a_typeid, 'b_typeid, T_typeid, xs).")


def reject(case):
    label, file, old, new, fn, reason = case
    c.mutate_ghost("body_unwind", label, file, (old, new))
    c.audit_assumptions(label)
    failure(c.run(label, [VF, "-skip_specless_fns", *c.UNWIND, label + "/lib.rs"], negative=True), fn, reason)


def main():
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        slots(prepare())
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
    count = len(slot_controls()) + len(list(controls()))
    print(f"Reference conversion, {count} VeriFast controls, one rustc rejection and the "
          f"wide pointer control passed in "
          f"{time.monotonic() - start:.1f}s, peak child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
