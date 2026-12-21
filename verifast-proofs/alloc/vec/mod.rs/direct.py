"""Expose the plain mutable reference to callers of the guarded public push."""
from pathlib import Path
import re

from functional import GHOST
from guarded import SLOT_CONDITION
from indexed import change, section

HERE = Path(__file__).resolve().parent


def ordinary_view():
    # Reuse the covariant view's Send and shortening proofs. Its entire
    # ownership here is just the original borrow of the vector's contents.
    base = (HERE / "loans.rs").read_text().split("impl<'a, T, A: Allocator> Loan")[0]
    base = base[base.index("// One ordinary mutable"):]
    # Neither a witness region nor an extra token occurs in the input.
    base = base.split("/*@\n// Existing clients")[0]
    base = change(base, section(base, "// r records", "pred_ctor contents"), "pred_ctor contents")
    base = change(base, "    (std::mem::size_of::<T>() == 0 || lifetime_inclusion(r, id.lft)) == true &*&\n", "")
    base = change(base, "    if std::mem::size_of::<T>() != 0 { lifetime_inclusion_trans('a1, 'a0, r); }\n", "")
    attach = section((HERE / "loan_clients.rs").read_text(), "unsafe fn from_borrow", "\n}")
    bound = "(std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, r)) == true;"
    base = change(base, " &*&\n    " + bound, ";")
    attach = change(attach, " &*& " + bound, ";")
    base = base.replace("    assert exists::<lifetime_t>(?r);\n", "").replace(", r: lifetime_t)", ")")
    witness = "exists::<lifetime_t>(?r) &*& "
    base = change(base, witness, "").replace(", r)", ")")
    attach = change(attach, witness, "").replace(", r)", ")")
    return base + attach


def ordinary_slot(vec):
    lend = section(vec, "lem lend_slot<T, A>", "\n}")
    step = lend.index("    if std::mem::size_of::<T>() == 0 {")
    defer = change(lend[:step] + "}", "lend_slot", "defer_slot")
    defer = change(defer, f"req {SLOT_CONDITION} &*&\n        ", "req ")
    defer = change(defer, "full_borrow(k, <T>.full_borrow_content(t, base + len))",
                   "full_borrow(k, full_borrow_content_at_lft(aid.lft, t, base + len))")
    defer = defer.replace("Vec_full_borrow_content", "slot::contents")
    close = "            close slot::contents::<T, A>(t, x)();"
    return change(defer, section(defer, "            close <Vec<T, A>>.own", close), close)


def with_reference(method):
    original = section(method, "    ens thread_token", ";")
    values = original.split(" &*& ", 1)[1].removesuffix(";").replace("\n", "\n        ")
    # The value case preserves the full original contract. The other
    # case requires a closing token that hides the parent on success.
    code = change(method, "<T>.own(currentThread, value);\n    @*/\n    /*@\n    ens", """<T>.own(currentThread, value) &*&
        exists::<push_mode>(?mode) &*&
        match mode {
            values => true,
            reference(loan, access, frac) =>
                close_full_borrow_token_strong_(loan, slot::contents::<T, A>(currentThread, self), frac) &*&
                lifetime_inclusion(access, loan) == true &*&
                (n == cap || std::mem::size_of::<T>() == 0 || lifetime_inclusion(access, id.lft)) == true
        };
    @*/
    /*@
    ens""")
    code = change(code, original, """    ens thread_token(currentThread) &*&
        match mode {
            values => """ + values + """,
            reference(loan, access, frac) =>
                [frac]lifetime_token(loan) &*&
                if n == cap {
                    result == Result::Err(value) &*& <T>.own(currentThread, value)
                } else {
                    n < cap &*& result == Result::Ok(p + n) &*&
                    full_borrow(access, <T>.full_borrow_content(currentThread, p + n))
                }
        };""")
    code = change(code, "    on_unwind_ens\n", """    on_unwind_ens
        (match mode {
            values => true,
            reference(loan, access, frac) =>
                close_full_borrow_token_strong_(loan, slot::contents::<T, A>(currentThread, self), frac)
        }) &*&
""")
    code = change(code, section(code, "    safety_proof {", "    }\n    @*/"), """    safety_proof {
        split_receiver::<T, A>('a, _t, self);
        open_full_borrow_strong_('a, slot::contents::<T, A>(_t, self));
        open slot::contents::<T, A>(_t, self)();
        assert *self |-> ?v0;
        assert Vec(_t, v0, ?aid, _, _, _);
        Vec_inv();
        lifetime_inclusion_trans('a, lft_of_type::<A>(), aid.lft);
        close exists(reference('a, 'a, _q_a));
        let outcome = call();
        match outcome {
            unwinding => {
                restore_header(self, 1, v0);
                close slot::contents::<T, A>(_t, self)();
                slot::finish('a, _t, self);
            }
            returning(ret) => {
                match ret {
                    Result::Ok(ptr) => { close_ref_mut_own::<'a, T>(_t, ptr); }
                    Result::Err(item) => {}
                }
                close <std::result::Result<&'a mut T, T>>.own(_t, ret);
            }
        }
    }
    @*/""")
    code = change(code, "        //@ Vec_inv();", "        //@ open exists(mode);\n        //@ Vec_inv();")
    err = "            return Err(value);"
    code = change(code, err, """            /*@
            match mode {
                values => {}
                reference(loan, access, frac) => {
                    close slot::contents::<T, A>(currentThread, self)();
                    slot::finish(loan, currentThread, self);
                }
            }
            @*/
""" + err)
    ok = "        Ok(unsafe { &mut *end })"
    code = change(code, ok, """        /*@
        match mode {
            values => {}
            reference(loan, access, frac) => {
                Vec_inv();
                defer_slot(loan, currentThread, self, id, p, n);
                full_borrow_mono(loan, access, full_borrow_content_at_lft(id.lft, currentThread, end));
                if std::mem::size_of::<T>() == 0 {
                    lend_zst(access, id.lft, currentThread, end);
                } else {
                    full_borrow_at_lft_to_full_borrow(access, id.lft, currentThread, end);
                }
            }
        }
        @*/
""" + ok)
    if GHOST.sub("", code).split() != GHOST.sub("", method).split():
        raise SystemExit("Reference contract changed the push body")
    return code


def view_proof(spec):
    # The outer caller has a full borrow of ordinary storage. The
    # prototype opens this view without the allocator token of Vec.own.
    pre, safety = spec.split("safety_proof {")
    pre = re.sub(r"\bx\b", "view.ptr", pre)
    safety = """
    open <Loan<'a, T, A>>.own(_t, view);
    let x = view.ptr;""" + safety
    safety = safety.replace("open <vec::Vec<T, A>>.own(t, ?init);", "assert Vec(t, ?init, _, _, _, _);")
    safety = re.sub(r"^.*(?:<vec::Vec<T, A>>\.own|open_points_to\(|close_points_to\().*\n", "", safety, flags=re.M)
    return (pre + "safety_proof {" + safety).replace("Vec_full_borrow_content", "contents").replace(
        "vec::finish_receiver(", "finish(")


def select_values(text):
    # Other clients use the original exact-value contract.
    code = change(text, "req thread_token(", "req exists::<vec::push_mode>(vec::values) &*& thread_token(")
    return change(code, "    let outcome = call();", "    close exists(vec::values);\n    let outcome = call();")


def callers():
    reborrow = (HERE / "reborrow.rs").read_text()
    trip = (HERE / "round_trip.rs").read_text()
    end = "// Borrow a fraction"
    child = section(reborrow, "/*@\n// The caller", end).removesuffix(end) + "@*/"
    proof = view_proof(section(reborrow, "/*@\nreq thread_token", "}\n@*/"))
    module = change((HERE / "direct.rs").read_text(), "// VIEW", ordinary_view())
    module = change(module, "// CHILD", child)
    module = change(module, "// REBORROW_CONTRACT", proof)

    # Recheck the same Rust caller with the full value-level contract.
    fn = trip[trip.index("pub(crate) fn round_trip"):]
    fn = change(fn, "pub(crate) fn round_trip", "fn use_values")
    fn = change(fn, "x: &'a mut Vec<T, A>", "view: Loan<'a, T, A>")
    spec = section(fn, "/*@\nreq thread_token", "}\n@*/")
    fn = change(fn, spec, select_values(view_proof(spec)))
    fn = change(fn, "    match x.push_within_capacity(value)", """    let x = view.ptr;
    let mut input = Some(value);
    //@ close <std::option::Option<T>>.own(currentThread, Option::None);
    match x.push_within_capacity(input.take().unwrap())""")
    fn = re.sub(r"\b(saved_vec|tracked_slot|take_prefix)\b", r"round_trip::\1", fn)
    return change(module, "// VALUE_CLIENT", fn)


def install(tree):
    root = Path(tree)
    path = root / "vec/mod.rs"
    old = path.read_text()
    method, = re.findall(r"^    pub fn push_within_capacity.*?^    }$(?!\n    @)", old, re.M | re.S)
    code = change(old, method, with_reference(method))
    source = (HERE / "verified/vec/mod.rs").read_text()
    code += "\n/*@\n" + ordinary_slot(source) + "\n@*/\n" + (HERE / "split.rs").read_text()
    path.write_text(code)
    for name in ("round_trip.rs", "reborrow.rs"):
        client = root / name
        client.write_text(select_values(client.read_text()))
    (root / "slot.rs").write_text(callers())
    with (root / "lib.rs").open("a") as out:
        out.write("\nmod slot;\n")


def compare_mir(code, *, unwind):
    # The two contracts must describe the very same executable client.
    ref, val = [section(code, "fn use_" + name + "(", "\n}") for name in ("reference", "values")]
    calls = ("::take(", "::unwrap(", "::push_within_capacity(", "core::mem::replace::<T>(", "::pop(")
    if ref != val.replace("fn use_values(", "fn use_reference(") or any(ref.count(s) != 1 for s in calls):
        raise SystemExit("Direct caller MIR or public call mismatch")
    if unwind and len(re.findall(r"\(cleanup\): \{\s*drop\(", ref)) != 3:
        raise SystemExit("Review cleanup of the input, replacement and original element")


# Each change must fail inside the expected function for the intended reason.
CLIENT = "slot::use_reference"
PUSH = "vec::Vec::<T, A>::push_within_capacity"
CHOICE = "vec::reference(k, access, q)"
DEFER = "defer_slot(loan, currentThread, self, id, p, n);"
MUTATIONS = (
    ("slot_whole_loan", "slot.rs", CHOICE, "vec::reference(k, k, q)",
     CLIENT, "Cannot prove n = cap || sizeof(T_typeid) = 0 || lifetime_inclusion(access,",
     "lifetime_inclusion(access, id.lft)"),
    ("slot_whole_call", "slot.rs", CHOICE, "vec::reference(k, func_lft, q)",
     CLIENT, "Cannot prove lifetime_inclusion(access, loan)", "lifetime_inclusion(access, loan) == true"),
    ("slot_live_parent", "slot.rs", "open_full_borrow(q, access, cell);", "assert *x |-> _;",
     CLIENT, "No matching heap chunks: points_to_<vec::Vec<T, A>>", "assert *x |-> _;"),
    ("slot_no_split", "vec/mod.rs", "split_allocator_loan::<A>(k, ordinary, part);",
     "full_borrow_split(k, ordinary, guard);", "vec::split_receiver",
     "Cannot prove lifetime_inclusion(k, lft_of_type(A_typeid))", "lifetime_inclusion(k, lft_of_type::<A>())"),
    ("slot_no_conversion", "vec/mod.rs", "full_borrow_at_lft_to_full_borrow(access, id.lft, currentThread, end);",
     "", PUSH, "No matching heap chunks: full_borrow(access", "full_borrow(access, <T>.full_borrow_content"),
    ("slot_open_error", "vec/mod.rs", "slot::finish(loan, currentThread, self);",
     "", PUSH, "No matching heap chunks: [frac", "[frac]lifetime_token(loan)"),
    ("slot_missing_child", "slot.rs", "open_lifetime_intersection_token(q, func_lft, k);", "assert true;",
     CLIENT, "No matching heap chunks: [q]lifetime_token(lifetime_intersection", "end_child('a, local, receiver, q);"),
    ("slot_retained_header", "vec/mod.rs", DEFER, DEFER + "\n                assert *self |-> _;",
     PUSH, "No matching heap chunks: points_to_<vec::Vec<T, A>>", "assert *self |-> _;"),
)
