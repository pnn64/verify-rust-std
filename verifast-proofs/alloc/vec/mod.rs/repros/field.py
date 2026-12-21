"""Check a reference returned through a borrowed allocator field."""

from repros import closed
from indexed import change, section
from pathlib import Path
import check as c
from functional import GHOST
import shutil
import re


# Adapt the existing exact round trip to a mutable loan of Vec<T, &'r A>.
# Keep its slot protocol and both branches of its unwind postcondition.
def trip():
    code = (c.HERE / "round_trip.rs").read_text()
    code = code[code.index("pub(crate) fn round_trip") :]
    code = change(
        code,
        "pub(crate) fn round_trip<'a, T, A: Allocator>(x: &'a mut Vec<T, A>,",
        "fn field_trip<'s, 'r: 's, T, A: Allocator>(view: Field<'s, 'r, T, A>,",
    )
    pre, safety = code.split("safety_proof {")
    pre = change(
        pre,
        "?n) &*& v.len == n &*&",
        """?n) &*& v.len == n &*&
    lifetime_inclusion('s, 'r) == true &*& lifetime_inclusion('r, id.lft) == true &*&""",
    )
    pre = re.sub(r"\bx\b", "view.ptr", pre)
    code = pre + "safety_proof {" + safety
    code = change(
        code,
        section(code, "    let receiver =", "    open <vec::Vec<T, A>>.own(t, ?init);"),
        """    let x = view.ptr;
    let receiver = field_storage::<'r, T, A>(t, x);
    open Field_own::<'s, 'r, T, A>(t, view);
    open_full_borrow(_q_s, 's, receiver);
    open field_storage::<'r, T, A>(t, x)();
    assert *x |-> ?init;""",
    )
    code = change(code, "    open_points_to(&(*x).buf);\n    close_points_to(x);\n", "")
    code = change(
        code,
        section(code, "    assert *x |-> ?last;", "    leak full_borrow('a, receiver);"),
        """    close field_storage::<'r, T, A>(t, x)();
    close_full_borrow(receiver);
    leak full_borrow('s, receiver);""",
    )
    code = change(
        code,
        "    match x.push_within_capacity(value) {",
        """    let x = view.ptr;
    match field_insert/*@::<'s, 'r, T, A>@*/(Field { ptr: x, local: PhantomData }, value) {""",
    )
    code = change(code, "let popped = x.pop();", "let popped = unsafe { x.vf_pop() };")
    code = change(
        code,
        section(
            code,
            "            //@ lifetime_inclusion_trans(k, func_lft, 'a);",
            "            //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);",
        ),
        """            //@ lifetime_inclusion_trans(k, func_lft, 's);
            //@ lifetime_inclusion_trans(k, 's, 'r);
            //@ lifetime_inclusion_trans(k, 'r, id.lft);""",
    )
    return code.replace("saved_vec::<T, A>", "saved_vec::<T, &'r A>")


def methods(src):
    code = (c.HERE / "repros/field.rs").read_text()
    helper = section((c.HERE / "repros/backing.rs").read_text(), "lem append_slot<T>", "\n}")
    code = change(code, "APPEND_SLOT", helper)
    # Copy the full push contract, including all header recovery resources.
    head = src.split("unsafe fn vf_push_within_capacity", 1)[1]
    push = section(head, "    /*@\n    req", "    { unsafe {").removesuffix("    { unsafe {").rstrip()
    push = push.replace("struct_Vec_padding", "vec::struct_Vec_padding").replace("self", "view.ptr")
    push = change(
        push,
        "?cap, ?n) &*&",
        "?cap, ?n) &*&\n        lifetime_inclusion('s, 'r) == true &*& lifetime_inclusion('r, id.lft) == true &*&",
    )
    code = change(code, "// PUSH", push)
    client = trip()
    spec = section(client, "/*@\nreq thread_token", "@*/\n/*@\nsafety_proof").removesuffix("\n/*@\nsafety_proof")
    return (
        code
        + "\n"
        + client
        + """
// Give the reference lifetimes names at the construction site. This
// adapter checks the same functional clauses as field_trip.
unsafe fn through_field<'s, 'r: 's, T, A: Allocator>(x: &'s mut Vec<T, &'r A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
"""
        + spec.replace("view.ptr", "x")
        + """
{
    field_trip/*@::<'s, 'r, T, A>@*/(Field { ptr: x, local: PhantomData }, value, replacement)
}
"""
    )


def install(tree):
    root = Path(tree)
    extra = methods((root / "vec/mod.rs").read_text())
    if root.name == "body_proof":
        c.require(extra.count("let outcome = call();") == 2, "Review abort safety proofs")
        extra = extra.replace("let outcome = call();", "let returned = call(); let outcome = returning(returned);")
    with (root / "round_trip.rs").open("a") as out:
        out.write("\n" + extra)


def verify(log, unwind):
    # Check the functional bodies, including all dependencies. Public
    # bodies in this crate are a Rust baseline for the MIR comparison.
    for prefix, names in c.SELECTED.values():
        for name in names:
            c.check_body(log, prefix + "vf_" + name, safe=False)
    for name, count in (
        ("Field_own_mono", 1),
        ("append_slot", 2),
        ("close_same", 1),
        ("field_insert", 3 if unwind else 2),
        ("field_trip", 6 if unwind else 2),
        ("through_field", 3 if unwind else 1),
    ):
        fn = "round_trip::" + name
        c.check_body(log, fn, safe=name in ("field_insert", "field_trip", "Field_own_mono"))
        body = log.split(f"Verifying function '{fn}'", 1)[1].split("Verifying function '", 1)[0]
        c.require(body.count("Executing return statement") == count, "Review exits in " + name)
    print(
        "Checked the field loan, safe insert and replacement caller, including the inverse for an arbitrary later value"
    )


def mir_function(code, name):
    bodies = re.findall(rf"^fn {name}\(.*?^}}", code, re.M | re.S)
    c.require(len(bodies) == 1, "Review MIR for " + name)
    return bodies[0]


def check_mir(root, private, args, names):
    unwind = root.name == "body_unwind"
    baseline = Path("via_public" if unwind else "public")
    shutil.copytree(root, baseline)
    path = baseline / "round_trip.rs"
    text = path.read_text()
    if not unwind:
        call = "vf_round_trip(&mut w, value, replacement)"
        text = change(text, call, call[3:])
    start = text.index("fn field_insert<")
    suffix = change(
        text[start:], "unsafe { view.ptr.vf_push_within_capacity(value) }", "view.ptr.push_within_capacity(value)"
    )
    path.write_text(text[:start] + change(suffix, "unsafe { x.vf_pop() }", "x.pop()"))
    public = c.run("Public calls through allocator field", args, cwd=baseline)
    for name in (*names, "field_insert", "field_trip", "through_field"):
        left = mir_function(private, name)
        right = mir_function(public, name)
        normalized = left.replace("vf_round_trip::", "round_trip::").replace("::vf_", "::")
        c.require(normalized == right, "Changed MIR for " + name)

    insert = mir_function(private, "field_insert")
    trip = mir_function(private, "field_trip")
    bridge = mir_function(private, "through_field")
    outer = mir_function(private, "apply" if unwind else "lend_round_trip")
    c.require(
        outer.count("through_field::")
        == bridge.count("field_trip::")
        == insert.count("::vf_push_within_capacity(")
        == 1
        and "drop(" not in insert + bridge,
        "Review field adapters",
    )
    calls = ("field_insert::", "core::mem::replace::<T>", "::vf_pop(")
    c.require(
        all(trip.count(call) == 1 for call in calls)
        and trip.index(calls[0]) < trip.index(calls[1]) < trip.index(calls[2]),
        "Review field replacement",
    )
    if unwind:
        # A T drop can run only during cleanup. In apply both option
        # locals are empty at each reachable implicit drop.
        def drops(body):
            names = {v: k for k, v in re.findall(r"debug (\w+) => (_\d+);", body)}
            return [names.get(v) for v in re.findall(r"^\s*drop\((_\d+)\)", body, re.M)]

        c.require(
            trip.count("drop(")
            == len(re.findall(r"bb\d+ \(cleanup\): \{\s*drop\(_\d+\).*unwind terminate\(cleanup\)", trip))
            == 2
            and drops(trip) == ["original", "replacement"],
            "Review field cleanup",
        )
        c.require(
            outer.count("drop(") == 5
            and drops(outer) == ["result", "result", "inputs", "result", "inputs"]
            and outer.count("::take(") == outer.count("::unwrap(") == 2,
            "Review apply cleanup",
        )
    else:
        c.require("drop(" not in trip + outer, "Review abort field loan")
        scope = mir_function(private, "scoped_buffer")
        c.require(
            re.search(r"ManuallyDrop::<(?:vec::)?Vec<T, &A>>::new\(move _\d+\)", scope) and "drop(" not in scope,
            "Review disposal of the temporary vector",
        )
    print("Lender and field client MIR match public calls. Checked temporary header and cleanup.")


# Keep the client and lender identical on both sides. Substitute the
# production projections for the two annotated modules and explicitly
# require body comparisons for every selected method and functional copy.
def refine(case):
    tree, args = case
    root = Path(tree)
    before = Path(tree + "_original")
    shutil.copytree(root, before)
    for path, marker in (
        ("vec/mod.rs", "// Appended to the covariant vec module"),
        ("raw_vec/mod.rs", "// Appended to the covariant raw_vec module"),
    ):
        code = (root / path).read_text()
        original = (Path("body_original") / path).read_text()
        c.require(code.count(marker) == 1, "Review " + marker)
        (before / path).write_text(original + "\n" + code[code.index(marker) :])
    log = c.run(
        "Refinement " + tree,
        [
            str(closed.BIN / "refinement-checker"),
            *c.REFINE[1:],
            args,
            str(before / "lib.rs"),
            str(root / "lib.rs"),
        ],
    )
    c.require("No refinement errors found" in log, log[-1000:])
    for prefix, names in c.SELECTED.values():
        for name in names:
            for tag in ("", "vf_"):
                c.require("Checking function body " + prefix + tag + name + "\n" in log, "Missing " + tag + name)
    c.require(log.count("Entering inlined call of vec::" + c.MAXIMUM) == 2, "Missing scalar")
    print("Refined all 11 public methods and their copies in", tree)


def controls():
    give = "full_borrow_at_lft_to_full_borrow('s, aid.lft, t, ptr);"

    def case(name, fn, old, new, proto=False, abort=False):
        return name, "round_trip.rs", old, new, "round_trip::" + fn, proto, abort

    yield case("implicit", "field_insert", "fn field_insert<'s, 'r: 's, T", "fn field_insert<'s, 'r, T", True)
    yield case("proof", "field_insert", "lifetime_inclusion_trans('s, 'r, aid.lft);", "", True)
    yield case("slot", "field_insert", give, "", True)
    yield case(
        "stale",
        "field_insert",
        "append_slot(aid.lft, base, len);",
        "assert later == value;\n                            append_slot(aid.lft, base, len);",
        True,
    )
    yield case("restore", "field_insert", "vec::restore_header(x, 1, init);", "", True)
    yield case("mono", "Field_own_mono", "full_borrow_mono('s0, 's1, field_storage::<'r, T, A>(t, view.ptr));", "")
    yield case(
        "borrow",
        "field_trip",
        "//@ let key = create_ghost_cell(value);",
        "//@ let key = create_ghost_cell(value);\n            //@ assert lifetime_inclusion('s, lft_of_type::<&'r A>()) == true;",
    )
    yield case("index", "field_trip", "//@ lifetime_inclusion_trans(k, 'r, id.lft);", "")
    yield case(
        "coverage", "scoped_buffer", "//@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);", "", abort=True
    )
    yield "source", "vec/mod.rs", "    //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);", "", "vec::lend", False, False
    yield case(
        "wrong",
        "through_field",
        "local: PhantomData }, value, replacement)",
        "local: PhantomData }, replacement, value)",
    )


def reject(case):
    name, file, old, new, fn, prototype, abort = case
    root = "body_proof" if abort else "body_unwind"
    text = Path(root, file).read_text()
    start = ("lem " if name == "mono" else "fn ") + fn.split("::")[-1] + "<"
    original = text[text.index(start) :]
    label = "field_" + name
    altered = change(original, old, new)
    c.mutate_ghost(root, label, file, (original, altered))
    c.audit_assumptions(label)
    if name in ("implicit", "wrong"):
        c.run(
            "Rust accepts " + label,
            [
                "rustc",
                "+nightly-2026-09-25",
                *c.UNWIND_ARGS.split(),
                "--emit=metadata",
                "--crate-type=lib",
                "lib.rs",
            ],
            cwd=label,
        )
    else:
        c.require(
            GHOST.sub("", text).split() == GHOST.sub("", Path(label, file).read_text()).split(),
            "Changed Rust " + name,
        )
    cmd = [
        str(closed.BIN / "verifast"),
        "-skip_specless_fns",
        *(c.ABORT if abort else c.UNWIND),
        label + "/lib.rs",
    ]
    log = c.run(label, cmd, negative=True)
    first = next((l for l in log.splitlines() if ": error:" in l), "")
    context = (
        f"Function '{fn}': Function prototype implementation check" if prototype else f"Verifying function '{fn}'"
    )
    expected = {
        "implicit": "Cannot prove lifetime_inclusion(lft_of('s_typeid), lft_of('r_typeid))",
        "proof": "Cannot prove lifetime_inclusion(lft_of('s_typeid), get_std::alloc::alloc_id_t_lft(id))",
        "slot": "No matching heap chunks: full_borrow(lft_of('s_typeid)",
        "stale": "Cannot prove v0 = value.",
        "restore": "No matching heap chunks: points_to<raw_vec::RawVec<T, &'r A>>",
        "mono": "No matching heap chunks: full_borrow(lft_of('s1_typeid)",
        "borrow": "Cannot prove lifetime_inclusion(lft_of('s_typeid), lft_of_type(ref_typeid('r_typeid, A_typeid)))",
        "index": "Cannot prove lifetime_inclusion(lifetime_intersection(func_lft, local), get_std::alloc::alloc_id_t_lft(id))",
        "coverage": "lifetime_intersection(lifetime_intersection(func_lft, outer), inner))), get_std::alloc::alloc_id_t_lft(id))",
        "source": "Cannot prove lifetime_inclusion(lft_of('a_typeid), get_std::alloc::alloc_id_t_lft(id))",
        "wrong": "Cannot prove prefix = append(xs, cons(replacement, nil))",
    }
    c.require(expected[name] in first and ": note: " + context in log, log[-3500:])
    print(first)
