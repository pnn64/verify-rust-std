"""Generate the exact caller for the repeated slot check and test its obligations."""

from pathlib import Path

import check as c
from indexed import change, section
from repros import backing, closed

HERE = Path(__file__).resolve().parent


# Replace the single exchange of round_trip by an arbitrary sequence.
# Reuse its prefix, spare-storage, loan recovery and unwind obligations.
def exact_client(original):
    source = (c.HERE / "round_trip.rs").read_text()
    pre = original[: original.index("unsafe fn from_borrow")]
    slot = original[original.index("// The only data field") : original.index("// Keep the exact returned")]
    frame = "/*@\n" + section(source, "pred_ctor tracked_slot", "@*/")
    body = backing.exact_view(source)
    body = change(body, "replacement: T)", "replacement: T, count: usize)")
    body = change(
        body,
        "cons(some(replacement), tail(spare))",
        "cons(some(if count % 2 == 0 { value } else { replacement }), tail(spare))",
    )
    body = change(
        body,
        "prefix == append(xs, [replacement])",
        "prefix == append(xs, [if count % 2 == 0 { value } else { replacement }])",
    )
    body = change(
        body,
        "result.original == value &*& result.popped == Option::Some(replacement);",
        """if n == cap || count % 2 != 0 {
        result.original == value &*& result.popped == Option::Some(replacement)
    } else {
        result.original == replacement &*& result.popped == Option::Some(value)
    };""",
    )
    body = change(
        body,
        section(
            body,
            "            //@ let q = lifetime_token_trade(k, 1/2, id.lft);",
            "            //@ lifetime_token_trade_back(q, id.lft);",
        ),
        """            //@ assert points_to_at_lft(id.lft, slot, value);
            let original = unsafe { update_slot::<T, A>(slot, replacement, count, false) }.unwrap();
            //@ let next = if count % 2 == 0 { value } else { replacement };
            //@ let other = if count % 2 == 0 { replacement } else { value };
            //@ open <std::option::Option<T>>.own(t, Option::Some(other));
            //@ assert points_to_at_lft(id.lft, slot, next);""",
    )
    for op in ("push_within_capacity(value)", "pop()"):
        body = change(body, "x." + op, "unsafe { x.vf_" + op + " }")
    contract = section(
        slot[slot.index("fn repeat_replace") :], "/*@\nreq thread_token", "/*@\nsafety_proof {"
    ).split("/*@\nsafety_proof {")[0]
    contract = change(
        contract, "(*s).ptr |-> ?p &*& points_to_at_lft(?storage, p,", "points_to_at_lft(?storage, ptr,"
    )
    contract = contract.replace(
        "(*s).ptr |-> p &*& points_to_at_lft(storage, p,", "points_to_at_lft(storage, ptr,"
    )
    fn = change(
        (HERE / "repeat.rs").read_text().split("// EXACT_ADAPTER\n")[1],
        "// UPDATE_CONTRACT",
        contract.strip(),
    )
    return pre + slot + frame + "\n\n" + fn + "\n" + body


def extra(exact):
    if exact:
        step = "ghost_cell_mutate(key, next);"
        yield "record_other", "use_exact", step, step.replace("next", "other")
        slot = "assert points_to_at_lft(id.lft, slot, value);"
        yield "alias_header", "use_exact", slot, slot + "\n            //@ assert *x |-> _;"
        pair = "result.original == replacement &*& result.popped == Option::Some(value)"
        yield "even_pair", "use_exact", pair, "result.original == value &*& result.popped == Option::Some(replacement)"
        yield "odd_pair", "use_exact", "if n == cap || count % 2 != 0", "if n == cap"
        yield "spare_head", "use_exact", "cons(some(if count % 2 == 0 { value } else { replacement }), tail(spare))", "cons(some(replacement), tail(spare))"
        more = "prefix == append(xs, [if count % 2 == 0 { value } else { replacement }])"
        yield "unwind_head", "use_exact", more, "prefix == append(xs, [replacement])"
        yield "close_cell", "use_exact", "//@ close_full_borrow(cell);", "//@ assert true;"
        yield "lost_end", "use_exact", "end_lifetime(local);", "assert true;"
    else:
        yield "no_capture", "acquire", "open vec::held::<T, A>('a, t, ptr);", "assert true;"
        gate = "open_full_borrow(q, 'a, borrowed);"
        yield "double_open", "exchange", gate, gate + "\n                //@ " + gate
        yield "long_access", "exchange", gate, gate + "\n                //@ assert lifetime_inclusion('a, storage) == true;"
        yield "slot_recovery", "exchange", "close_full_borrow(borrowed);", "assert true;"
        yield "handle_alias", "exchange", gate, gate + "\n                //@ assert *view.ptr |-> _;"
        yield "two_owners", "exchange", "leak full_borrow('a, borrowed);", "leak full_borrow('a, borrowed);\n                //@ assert points_to_at_lft(storage, view_slot.ptr, _);"


def small_cases():
    # The isolated generic Rust bodies run in under a second each.
    a = "change_value"
    b = "repeat_replace"
    yield "no_coverage", a, "lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), storage);", "assert true;"
    yield "keep_token", a, "lifetime_token_trade_back(q, storage);", "assert true;"
    yield "duplicate", a, "close_points_to_at_lft(p);", "close_points_to_at_lft(p);\n    //@ assert *p |-> _;"
    yield "unchanged", a, "points_to_at_lft(storage, p, value) &*&\n    <T>.own", "points_to_at_lft(storage, p, old) &*&\n    <T>.own"
    yield "return_new", a, "else { Option::Some(old) }", "else { Option::Some(value) }"
    yield "undo_on_drop", a, "points_to_at_lft(storage, p, value) &*& <T>.own", "points_to_at_lft(storage, p, old) &*& <T>.own"
    yield "skip_iteration", b, "if (count - left) % 2 == 0", "if (count - left) % 2 != 0"
    yield "wrong_return", b, "Option::Some(if count % 2 == 0 { value } else { old })", "Option::Some(if count % 2 == 0 { old } else { value })"
    yield "bad_parity", b, "if count % 2 == 0 { old } else { value }) &*&\n    <T>.own", "if count % 2 == 0 { value } else { old }) &*&\n    <T>.own"
    yield "lost_current", b, "if count % 2 == 0 { old } else { value }) &*& <T>.own", "value) &*& <T>.own"
    yield "lost_owner", b, " &*& <T>.own(currentThread, outside)", ""
    yield "consumed_twice", b, "core::mem::drop(pending.take().unwrap());", "core::mem::drop(pending.take().unwrap());\n        //@ assert <T>.own(currentThread, outside);"


REASONS = {
    "no_capture": "exists0<lifetime_t>(_)",
    "double_open": "full_borrow(lft_of('a_typeid), full_borrow_content_at_lft(T_typeid, storage, t,",
    "slot_recovery": "full_borrow(lft_of('a_typeid), full_borrow_content_at_lft(T_typeid, storage, t,",
    "long_access": "Cannot prove lifetime_inclusion(lft_of('a_typeid), storage)",
    "handle_alias": "points_to_<vec::Vec<T, A>>(get_slot::Loan_ptr(view), _)",
    "two_owners": "points_to_at_lft<T>(storage, get_slot::Slot_ptr(s), _)",
    "record_other": "Cannot prove replacement == (%(count, 2) = 0 ? item : replacement)",
    "alias_header": "points_to_<vec::Vec<T, A>>(get_slot::Loan_ptr(view), _)",
    "even_pair": "Cannot prove get_returned::Returned_original(result3) = value",
    "odd_pair": "Cannot prove get_returned::Returned_original(result3) = replacement",
    "unwind_head": "Cannot prove append(xs, cons(value, nil)) = append(xs, cons(replacement, nil))",
    "spare_head": "Cannot prove cons(some(nth(((n + 1) - 1), append(xs, cons(value, nil)))), tail(spare))",
    "close_cell": "full_borrow(lifetime_intersection(func_lft, local), slot::tracked_slot(",
    "lost_end": "[_]lifetime_dead_token(local)",
}


def isolate():
    # Keep both the Slot definition and the actual functions verbatim.
    # No alloc context, skip flag or external specifications in this run.
    source = Path("view_unwind/slot.rs").read_text()
    start = source.index("// The only data field")
    end = source.index("/*@\npred_ctor tracked_slot")
    prefix = "#![no_std]\nuse core::marker::PhantomData;\n//@ use std::option::Option;\n"
    code = prefix + source[start:end]
    path = Path("repeated.rs")
    path.write_text(code)
    cmd = [str(closed.BIN / "verifast"), "-rustc_args", c.UNWIND_ARGS, str(path)]
    log = c.run("Isolated replacement", [*cmd[:-1], "-verbose", "1", str(path)])
    c.require("0 errors found" in log and "inconsistency" not in log, log[-1800:])
    for name in ("change_value", "repeat_replace", "Slot_send", "Slot_own_mono"):
        c.check_body(log, name, safe=True)
    print(log.strip().splitlines()[-1])
    reasons = {
        "no_coverage": "Cannot prove lifetime_inclusion(func_lft, storage)",
        "keep_token": "lifetime_token(func_lft)",
        "duplicate": "points_to_<T>(p, _)",
        "unchanged": "own(T_typeid)(_t, v)",
        "return_new": "Cannot prove result3 = (discard ? std::option::Option::None : std::option::Option::Some(value))",
        "undo_on_drop": "own(T_typeid)(_t, v)",
        "skip_iteration": "Cannot prove old = value",
        "wrong_return": "Cannot prove result0 = (discard ? std::option::Option::None : std::option::Option::Some(",
        "bad_parity": "own(T_typeid)(_t, (%(count, 2) = 0 ? value : v))",
        "lost_current": "own(T_typeid)(_t, value)",
        "lost_owner": "own(T_typeid)(currentThread, __result0)",
        "consumed_twice": "own(T_typeid)(currentThread, outside0)",
    }
    for label, fn, old, new in small_cases():
        changed = change(code, old, new)
        c.require(c.indexed.GHOST.sub("", changed).split() == c.indexed.GHOST.sub("", code).split(), label)
        path.write_text(changed)
        log = c.run(label, cmd, negative=True)
        first = next((line for line in log.splitlines() if ": error:" in line), "")
        message = reasons.pop(label)
        if not message.startswith("Cannot prove"):
            message = "No matching heap chunks: " + message
        where = f"Verifying function '{fn}'"
        if label in ("unchanged", "undo_on_drop", "bad_parity", "lost_current"):
            where = f"Function '{fn}': Function prototype implementation check"
        c.require(message in first and ": note: " + where in log, log[:1200])
        print("Rejected", label, "in", where)
    c.require(not reasons, "Missing isolated mutation checks")
    # All five executable changes must type-check. The first VeriFast
    # diagnostic must identify the wrong result, unwind edge or arithmetic.
    rustc = [
        "rustc",
        "+nightly-2026-09-25",
        *c.UNWIND_ARGS.split(),
        "--crate-type=lib",
        "--emit=metadata",
        str(path),
    ]
    for label, fn, before, after, reason in (
        (
            "wrong_drop",
            "change_value",
            "if discard {\n        core::mem::drop(previous",
            "if !discard {\n        core::mem::drop(previous",
            "Cannot prove result3 = (discard ?",
        ),
        (
            "too_early",
            "repeat_replace",
            "if left == 0",
            "if left <= 1",
            "Cannot prove inside == (%(count, 2) = 0 ? old : value)",
        ),
        (
            "underflow",
            "repeat_replace",
            "left -= 1;",
            "left -= 2;",
            "Potential arithmetic underflow. (Cannot prove 0 <= (left - 2).)",
        ),
        (
            "discard_value",
            "repeat_replace",
            "pending.take().unwrap(), false);",
            "pending.take().unwrap(), true);",
            "Cannot prove discard <==> true",
        ),
        (
            "wrong_result",
            "repeat_replace",
            "if discard {\n        core::mem::drop(pending",
            "if !discard {\n        core::mem::drop(pending",
            "Cannot prove result0 = (discard ?",
        ),
    ):
        changed = change(code, before, after)
        c.require(c.indexed.GHOST.findall(code) == c.indexed.GHOST.findall(changed), label)
        path.write_text(changed)
        c.run("Rustc " + label, rustc)
        log = c.run(label, cmd, negative=True)
        first = next((line for line in log.splitlines() if ": error:" in line), "")
        c.require(reason in first and f": note: Verifying function '{fn}'" in log, log[:1200])
        print("Rejected", label, "in", fn)
