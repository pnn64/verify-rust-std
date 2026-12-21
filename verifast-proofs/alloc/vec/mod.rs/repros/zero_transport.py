"""Check ownership conversion of empty buffers and zero-sized prefixes."""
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
VF = [str(closed.BIN / "verifast"), "-skip_specless_fns"]
CALL = "vf_round_trip(x, inputs.original, inputs.popped)"
MOVE = "vf_round_trip(&mut *x, args.original, args.popped)"


def clause(code, start):
    c.require(code.count(start) == 1, "Review " + start)
    return " ".join(code.split(start)[1].split(";", 1)[0].split())


def prepare():
    c.prepare()
    root = Path("body_proof")
    for module, files in (
        (RAW, ("transport_raw.rs", "zero_inner.rs", "zero_take_inner.rs")),
        (VEC, ("transport.rs", "zero_prefix.rs", "zero_take_header.rs")),
        (CLIENT, ("zero_client.rs", "zero_move.rs")),
    ):
        with (root / module).open("a") as out:
            for file in files:
                out.write("\n" + (HERE / file).read_text())

    # Compare statements only. The released proofs are not part of this crate.
    src = (root / VEC).read_text()
    ownership = clause((c.HERE / "verified" / VEC).read_text(), "pred<T, A> <Vec<T, A>>.own(")
    resources = clause(src, "pred Vec_resources<T, A>(")
    c.require(ownership.split(" = ")[1] == resources.split(" = ")[1], "Changed Vec ownership")
    reference = (c.CONTEXT.parent / "verified" / VEC).read_text()
    expected = reference.split("lem Vec_own_mono<T0, T1, A0, A1>()")[1].split("\n{")[0]
    expected = expected.replace("Vec_own::<", "Vec_resources::<")
    actual = src.split("lem move_zero_ownership<T0, T1, A0, A1>(sample: *T1)")[1].split("\n{")[0]
    c.require(clause(actual, "req ").startswith(clause(expected, "req ") + " &*& "), "Missing Vec inputs")
    c.require(clause(actual, "ens ") == clause(expected, "ens ") + " &*& *sample |-> value",
              "Changed Vec result or lost sample")
    print("Matched the Vec ownership definition and required buffer and length expressions")
    shutil.copytree(root, "body_unwind")
    Path("body_unwind/loans.rs").write_text((c.HERE / "loans.rs").read_text())


def mir(case):
    tree, args = case
    # The production comparison goes through field.refine, including the scalar wrapper.
    c.mir(tree, args, copies=True)
    cmd = ["rustc", "+nightly-2026-09-25", *args.split(), "-Zunpretty=mir", "--crate-type=lib", "lib.rs"]
    private = c.run("Sample and client " + tree, cmd, cwd=tree)
    public = tree + "_public"
    c.mutate_ghost(tree, public, CLIENT, (CALL, CALL[3:]), (MOVE, MOVE[3:]))
    direct = c.run("Public calls " + tree, cmd, cwd=public)
    helper = field.mir_function(private, "prepare_zero")
    client = field.mir_function(private, "after_zero")
    c.require(helper == field.mir_function(direct, "prepare_zero") and
              client.replace("vf_round_trip::", "round_trip::") == field.mir_function(direct, "after_zero"),
              "Sample client MIR differs from public calls")
    c.require("drop(" not in helper + client and "unwind" not in helper and helper.count("&raw mut") == 1 and
              client.count("prepare_zero::") == client.count("vf_round_trip::") == 1 and
              client.index("prepare_zero::") < client.index("vf_round_trip::"), "Review sample moves or cleanup")
    # Check that the source becomes inert before the first raw read and
    # that the initialized destination, not the source, reaches the call.
    paths = {
        "take_inner": ("read::<RawVecInner<A>>", "RawVec::<T1, A> { inner:"),
        "take_header": ("take_inner::<T0, T1, A>", "Vec::<T1, A> { buf:"),
        "after_move": ("ManuallyDrop::<Returned<Vec<T0, A>, Returned<T1, T1>>>::new",
                       "as DerefMut>::deref_mut(", "take_header::<T0, T1, A>",
                       "write::<Vec<T1, A>>(copy _2,", "read::<Returned<T1, T1>>",
                       "= &mut (*_2);", "vf_round_trip::<T1, A>"),
    }
    for name, steps in paths.items():
        block = field.mir_function(private, name)
        c.require(block.replace("vf_round_trip::", "round_trip::") == field.mir_function(direct, name),
                  "Public MIR differs for " + name)
        c.require("drop(" not in block and "cleanup" not in block and
                  all(block.count(step) == 1 for step in steps) and
                  [block.index(step) for step in steps] == sorted(block.index(step) for step in steps),
                  "Review moves and cleanup for " + name + "\n" + block)
    print("Matched public MIR and checked sample, header moves and cleanup in", tree)


def verify(tree, flags):
    c.audit_assumptions(tree)
    log = c.run("VeriFast " + tree, [*VF, *flags, "-verbose", "1", tree + "/lib.rs"])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-3000:])
    if tree == "body_proof":
        c.check_body(log, "vec::" + c.MAXIMUM, safe=True)
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + "vf_" + name, safe=False)
    for name in (
        "raw_vec::preserve_pointer", "raw_vec::observe_inner", "raw_vec::move_raw_fields",
        "raw_vec::move_buffer", "raw_vec::move_spare", "vec::move_prefix", "vec::move_owners",
        "vec::observe_source", "vec::observe_value", "vec::move_zero", "vec::move_zero_ownership",
        "vec::move_storage", "raw_vec::take_inner", "vec::take_header", "round_trip::after_move",
        "round_trip::prepare_zero", "round_trip::after_zero", "round_trip::vf_round_trip",
    ):
        c.check_body(log, name, safe=False)
    decoder = log.split("Verifying function 'vec::move_storage'")[1].split("Verifying function '")[0]
    for phase in ("Producing function type precondition", "Consuming function type postcondition",
                  "Consuming lemma function pointer chunk"):
        c.require(phase in decoder, "Missing decoder check " + phase)
    print("Checked the decoder, owned conversion, pop, push_within_capacity, nine accessors and the round trip in", tree)
    print(log.strip().splitlines()[-1])


def moved_controls():
    fn = "round_trip::after_move"
    at = "    //@ close_points_to(x);"
    for label, forbidden, reason in (
        ("empty", "n > 0", "Cannot prove 0 < n."),
        ("empty_zst", "std::mem::size_of::<T0>() != 0 || n > 0",
         "Cannot prove !(sizeof(T0_typeid) = 0) || 0 < n."),
        ("allocated", "std::mem::size_of::<T0>() == 0 || cap == 0",
         "Cannot prove sizeof(T0_typeid) = 0 || cap = 0."),
        ("no_space", "std::mem::size_of::<T0>() == 0 || cap > 0",
         "Cannot prove sizeof(T0_typeid) = 0 || 0 < cap."),
        ("unrelated", "is_subtype_of::<T0, T1>() == true",
         "Cannot prove is_subtype_of(T0_typeid, T1_typeid) <==> true."),
        ("last", "n + 1 != usize::MAX", "Cannot prove !((n + 1) = 18446744073709551615)."),
        ("full", "n < usize::MAX", "Cannot prove n < 18446744073709551615."),
    ):
        yield label, CLIENT, at, at + "\n    //@ assert " + forbidden + ";", fn, reason
    yield ("no_subtype", CLIENT, " && is_subtype_of::<T0, T1>()) == true &*&", ") == true &*&", fn,
           "Cannot prove n = 0 || sizeof(T0_typeid) = 0 && is_subtype_of(T0_typeid, T1_typeid) <==> true.")
    yield ("no_stride", CLIENT, "    std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&", "",
           fn, "Cannot prove sizeof(T0_typeid) = sizeof(T1_typeid).")
    old = "ens *old |-> v &*& RawVec(currentThread, result"
    twice = "ens *old |-> v &*& RawVec(currentThread, v, id, p, cap) &*& RawVec(currentThread, result"
    yield ("second", RAW, old, twice, "raw_vec::take_inner", "No matching heap chunks: raw_vec::RawVec<T0, A>")
    yield ("align", RAW, "    std::mem::align_of::<T0>() == std::mem::align_of::<T1>();\n@*/\n/*@\nens *old",
           "    true;\n@*/\n/*@\nens *old", "raw_vec::take_inner",
           "Cannot prove %(get_pointer_address(p), std::alloc::Layout::align(std::alloc::Layout::new(T1_typeid))) = 0")
    yield ("wrong_len", VEC, "let out = Vec { buf, len };", "let out = Vec { buf, len: 0 };",
           "vec::take_header", "Cannot prove n = get_vec::Vec_len(mk_vec::Vec(")
    yield ("skipped", CLIENT, "    //@ vec::move_storage::<T0, T1>(sample, currentThread, id, p, cap, n);", "",
           fn, "No matching heap chunks: array_at_lft<T1>(")
    yield ("mismatch", CLIENT, "    (n == 0 || inputs.original == upcast::<T0, T1>(head(xs))) == true &*&", "",
           fn, " = upcast(head(xs)) <==> true.")
    yield ("swapped", CLIENT, MOVE, "vf_round_trip(&mut *x, args.popped, args.original)", fn,
           "Cannot prove prefix = append(vec::convert_elements(T0_typeid, T1_typeid, xs), "
           "cons(get_returned::Returned_popped(inputs), nil))")


def controls():
    match = "(n == 0 || input == upcast::<T0, T1>(head(xs))) == true"
    decode = "Cannot prove of_u8s_(T1_typeid, bs) = some(upcast(x))"
    source = "observe_source(id.lft, p);\n        observe_value(sample);"
    buffer = ("raw_vec::same_buffer(v.buf.inner,\n"
              "            upcast::<raw_vec::RawVec<T0, A0>, raw_vec::RawVec<T1, A1>>(v.buf).inner, 0) == true &*&")
    prefix = "prefix == vec::convert_elements::<T0, T1>(xs)"
    return (
        *moved_controls(),
        ("cast", RAW, "std::ptr::NonNull_upcast::<u8, u8>(v);", "", "raw_vec::preserve_pointer",
         "Cannot prove std::ptr::NonNull::as_ptr(uint8_t_typeid, upcast(v))"),
        ("record", RAW, "std::ptr::NonNull_new_as_ptr(w);", "", "raw_vec::preserve_pointer",
         "Cannot prove upcast(v) = v."),
        ("capacity", RAW, "req size == 0 || inner_fields::<A0, A1>(v).cap.as_inner() == v.cap.as_inner();",
         "req true;", "raw_vec::observe_inner", "Cannot prove raw_vec::same_buffer("),
        ("source", VEC, source, "observe_value(sample);", "vec::move_storage", "Cannot prove x = head(xs)"),
        ("sample", VEC, "observe_value(sample);", "", "vec::move_storage", decode),
        ("different", VEC, " &*& " + match + ";", ";", "vec::move_storage", decode),
        ("induct", VEC, "move_prefix::<T0, T1>(k, p + 1, n - 1, tail_, t);", "", "vec::move_prefix",
         "No matching heap chunks: array_at_lft<T1>(k, ptr_add_(p, 1, T1_typeid), (n - 1)"),
        ("owner", VEC, "        move_owners::<T0, T1>(t, xs);", "", "vec::move_storage",
         "No matching heap chunks: foreach<T1>(vec::convert_elements("),
        ("length", VEC, "upcast::<usize, usize>(v.len) == v.len &*&\n        " + buffer, buffer,
         "vec::move_zero_ownership", "upcast(get_vec::Vec_len(v)))) = get_vec::Vec_len(v)"),
        ("buffer", VEC, buffer, "", "vec::move_zero_ownership", "Cannot prove raw_vec::same_buffer("),
        ("supply", VEC, " &*& (v.len == 0 || agrees::<T0, T1>(of_u8s_::<T0>(nil), value)) == true;", ";",
         "vec::move_zero_ownership", "Cannot prove len = 0 || value = upcast(head(elems))"),
        ("swap", CLIENT, CALL, "vf_round_trip(x, inputs.popped, inputs.original)", "round_trip::after_zero",
         "Cannot prove prefix = append(vec::convert_elements(T0_typeid, T1_typeid, xs), cons(replacement, nil))"),
        ("lost", CLIENT, "prefix == append(vec::convert_elements::<T0, T1>(xs), [replacement])", prefix,
         "round_trip::after_zero", "Cannot prove prefix = vec::convert_elements(T0_typeid, T1_typeid, xs)"),
    )


def reject(case):
    name, file, old, new, fn, reason = case
    c.mutate_ghost("body_unwind", name, file, (old, new))
    c.audit_assumptions(name)
    log = c.run(name, [*VF, *c.UNWIND, name + "/lib.rs"], negative=True)
    error = next((line for line in log.splitlines() if ": error:" in line), "")
    c.require(reason in error and f": note: Verifying function '{fn}'" in log,
              f"{name} expected {reason!r} in {fn}\n{error}\n{log[-1800:]}")
    print(error)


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
            jobs.extend(pool.submit(reject, case) for case in controls())
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(f"Empty and zero-sized conversion and {len(controls())} controls passed in {time.monotonic() - start:.1f}s, "
          f"peak child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
