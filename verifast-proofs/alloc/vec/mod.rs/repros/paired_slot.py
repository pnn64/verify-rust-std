"""Lend a single slot with an opaque resource and check the nested replacement borrow."""

from pathlib import Path
import re

import check as c
from functional import GHOST
from indexed import change, section
from repros import caller_regions, closed, closed_slot, elided, frame, handoff, partition, prepaid, scoped_slot, segment

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT = partition.CLIENT
REQUEST = scoped_slot.REQUEST[:-1] + ", ?extra)"
GUARD = "support::<T>(id.lft, cap, f)"
PUBLIC = "activate_slot('a, id.lft, cap, f, _t, slot, true, key0);"
ACTIVATE = "vec::activate_slot(j, id.lft, cap, fraction, t, slot, true, key);"
REPLACE = "core::mem::replace/*@::<T, 'u>@*/(slot, pending.take().unwrap())"


def template():
    return (HERE / "paired_slot.rs").read_text().split("/*@\n")[1].split("@*/\n\n// REBORROW\n")


def vector(code):
    # The closed conversion supplies the typed support, the two inverse
    # implications, the zero-sized conversion and the ownership witnesses.
    code = closed_slot.vector(code)
    main, tail = scoped_slot.rules()
    main = main.split("pred request<")[0] + template()[0]
    forget = segment.forget_rule()
    code = frame.span(code, "// Close an unchanged receiver", "lem Vec_send<T, A>", main + "\n" + forget + "\n\n")
    c.require(code.count("[1/2]ghost_cell(key, v);") == 2, "Review tracked borrow")
    code = code.replace("[1/2]ghost_cell(key, v);", "[1/2]ghost_cell::<option<T>>(key, some(v));")
    tail = change(tail, "x: *Vec<T, A>, r: lifetime_t, f: real)", "x: *Vec<T, A>, f: real)")
    tail = tail.replace("support::<T>(id.lft, cap, r, f)", GUARD)
    tail = change(tail, "        full_borrow(k, " + GUARD + ") &*&\n", "")
    tail = change(tail, "first, k, q, ?key);", "first, k, q, ?key, " + GUARD + ");")
    tail = change(tail, "            close exists(r);\n", "")
    tail = change(tail, "    full_borrow_split(k, state, guard);\n", "")
    tail = change(tail, "start(k, k, t, x, v, id, p, cap, n, first, key);",
                  "start(k, k, t, x, v, id, p, cap, n, first, key, guard);")
    code += "\n/*@\n" + tail + "@*/\n"
    old = closed.method(code, c.PUSH)
    new = scoped_slot.untag(segment.push(old))
    new = change(new, scoped_slot.REQUEST, REQUEST)
    after = scoped_slot.REQUEST.replace("?", "")
    c.require(new.count(after) == 2, "Review cancellation")
    new = new.replace(after, REQUEST.replace("?", ""))
    new = change(new, "full_borrow(k0, current(currentThread, p + n, key))",
                 "lifetime_inclusion(lft_of_type::<A>(), id.lft) == true &*&\n            full_borrow(k0, sep(marked(id.lft, currentThread, p + n, key), extra))")
    new = change(new, segment.NARROW, """open backing::<T>(id.lft, cap)();
        open exists::<real>(?f);
        narrow('a, _t, self, f);""")
    new = change(new, "?amount, ?key0);", "?amount, ?key0, " + GUARD + ");")
    new = change(new, "current(_t, slot, key0)", "sep(marked(id.lft, _t, slot, key0), " + GUARD + ")")
    new = change(new, segment.FORGET, PUBLIC + "\n                    " + segment.FORGET)
    new = change(new, "//@ " + handoff.GIVE, "//@ Vec_inv();\n        //@ " + handoff.GIVE)
    c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed executable push")
    return change(code, old, new)


def client(code):
    src = scoped_slot.client(code)
    bare = "vec::segment(t, x, v, id, p, cap, n, spare, key)"
    pair = "sep(" + bare + ", True)"
    c.require(src.count(bare) == 3, "Review the child loan")
    src = src.replace(bare, pair)
    src = change(src, "    borrow(k, " + pair, "    close True();\n    close " + pair + "();\n    borrow(k, " + pair)
    src = change(src, "    open vec::segment::<T, A>", "    open " + pair + "();\n    open True();\n    open vec::segment::<T, A>")
    src, count = re.subn(r"(vec::(?:request|start)\([^()\n]+)\)", r"\1, True)", src)
    c.require(count == 8, "Unexpected number of requests")
    src = frame.span(src, "                // Lend a fraction", "            }\n        }\n    }\n    // The full child", template()[1])
    src = frame.span(src, "            //@ borrow_end(k0, vec::support", "            //@ assert points_to_at_lft", "")
    return src


def controls(lifetime):
    retain = {
        "decrement", "read", "none", "empty", "capacity", "write", "increment", "slot", "reference",
        "other", "prefix", "tail", "zst", "maxpop", "static", "second_access", "whole_pop", "wrong_last",
        "panic_last", "short_pop", "wrong_slot", "wrong_panic", "panic_join", "header", "short_push",
        "omit", "no_cancel", "prefix_owner", "no_append", "no_split", "no_join", "stale_tail", "old_prefix",
        "no_mark", "take_prefix", "take_tail", "take_end", "again", "early_end", "child_header", "wrong_key",
        "lost_fraction", "wrong_duration", "too_long", "no_child", "no_bound", "parent", "old_value",
        "no_recovery", "cancelled", "lost_unwind", "wrong_answer", "lost_parent",
    }

    def paired(text):
        text = text.replace("spare, k, q, key);", "spare, k, q, key, E);")
        return re.sub(r"borrow_end\(k, (vec::segment\([^)]+\))\);", r"borrow_end(k, sep(\1, True));", text)

    for label, fn, edits, proto, reason in scoped_slot.controls(lifetime):
        if label in retain:
            retain.remove(label)
            yield label, fn, [(paired(a), paired(b)) for a, b in edits], proto, reason
    c.require(not retain, "Missing controls " + str(retain))
    for label, fn, edits, proto, reason in closed_slot.controls(lifetime):
        if fn in ("activate_slot", "fund", "repay", "lend_zst"):
            if label == "key":
                reason = "ghost_cell<option<T>>((key + 1), some(v))"
            yield label, fn, edits, proto, reason
    trip, lend = "round_trip", "lend_slot"
    line = "\n                //@ "
    missing = "No matching heap chunks: "
    outer = "open_full_borrow(available/2, k0, outer);"
    start = "borrow(j, sep(cell, guard));"
    end = "borrow_end(j, sep(cell, guard));"
    access = "open_full_borrow(part/2, 'u, direct);"
    issued = PUBLIC.replace("'a", "k")
    forget = segment.FORGET.replace("'a", "k")
    for label, fn, proto, old, new, reason in (
        ("no_public", c.PUSH, True, issued, "", missing + "full_borrow("),
        ("no_forget", c.PUSH, True, forget, "", missing + "full_borrow("),
        ("keep_record", c.PUSH, True, forget, forget + "\n                    assert [1/2]ghost_cell::<option<T>>(key0, some(value));",
         missing + "[1/2]ghost_cell<option<T>>("),
        ("wrong_fraction", c.PUSH, True, issued, issued.replace(", f,", ", f/2,"), missing + "full_borrow("),
        ("take_support", lend, False, "let slot = p + n;",
         "assert support::<T>(id.lft, cap, q)();\n    let slot = p + n;", missing + "vec::support("),
        ("lost_extra", lend, False, "close sep(state, E)();", "", missing + "sep("),
        ("duplicate_extra", lend, False, "close sep(cell, E)();", "close sep(cell, E)();\n    assert E();", missing + "E()"),
        ("outer_twice", trip, False, outer, outer + line + outer, missing + "full_borrow(k0,"),
        ("early_slot", trip, False, outer, "assert *slot |-> _;" + line + outer, "points_to_<T>("),
        ("no_fund", trip, False, closed_slot.FUND, "assert true;", missing + "vec::trade<T>("),
        ("early_repay", trip, False, start, start + line + closed_slot.REPAY, missing + "vec::support("),
        ("no_joint", trip, False, start, "assert true;", missing + "full_borrow("),
        ("no_conversion", trip, False, ACTIVATE, "assert true;", missing + "full_borrow("),
        ("convert_parent", trip, False, ACTIVATE, ACTIVATE.replace("(j,", "(k0,"), missing + "full_borrow(k0,"),
        ("inner_parent", trip, False, "let_lft 'u = j;", "let_lft 'u = k0;",
         missing + "[_]lifetime_token(lft_of(typeid_of_lft(k0)))"),
        ("inner_call", trip, False, "let_lft 'u = j;", "let_lft 'u = func_lft;",
         "Cannot prove lft_of(typeid_of_lft(func_lft)) = lifetime_intersection(k0, j0)"),
        ("early_parent", trip, False, access, "assert *x |-> _;" + line + access, "points_to_<vec::Vec<T, A>>("),
        ("double", trip, False, access, access + line + access, missing + "full_borrow("),
        # Leave a quarter available for the attempted second opening.
        ("double_with_token", trip, False, access,
         line.join([access.replace("part/2", "part/4")] * 2), missing + "full_borrow("),
        ("no_update", trip, False, "ghost_cell_mutate(key, some(next));", "assert true;", "Cannot prove value0 == __result"),
        ("early_end_inner", trip, False, "close_full_borrow(direct);", "end_lifetime(j0);", missing + "lifetime_token(j0)"),
        ("no_outer_link", trip, False, "close_lifetime_intersection_dead_token(j0, k0);",
         "assert true;", missing + "[_]lifetime_dead_token("),
        ("no_restore", trip, False, end, "assert true;", missing + "[_]sep("),
        ("again_inner", trip, False, end, end + line + end, missing + "borrow_end_token("),
        ("unpaid", trip, False, closed_slot.REPAY, "assert true;", missing + "lifetime_token(func_lft)"),
        ("open_parent", trip, False, "close_full_borrow(outer);", "assert true;", "lifetime_token(k0)"),
    ):
        yield label, fn, [(old, new)], proto, reason


def mutate(case):
    if case[1] in ("activate_slot", "fund", "repay", "lend_zst"):
        return closed_slot.mutate(case)
    return segment.mutate(case)


def selected(tree, log, lifetime):
    mode = tree.split("_")[-1]
    partition.check_selection(log, mode)
    for name in ("fund", "repay", "move_zst_cell", "plain_owner", "supported_owner", "forget", "start", "cancel", "narrow"):
        c.check_body(log, "vec::" + name, safe=False)
    for name in ("begin_child", "recover_child"):
        c.check_body(log, "round_trip::" + name, safe=False)
    vec = Path(tree, VEC).read_text()
    src = Path(tree, CLIENT).read_text()
    push = closed.method(vec, c.PUSH)
    worker = prepaid.method(src, "round_trip")
    lender = prepaid.method(src, "keep_prefix")
    route = section(vec, "pred request<T, A>", "lem forget<") + push.split("safety_proof {")[0]
    for term in ("frac_borrow_lft_incl", "full_borrow_at_lft_to_full_borrow", "full_borrow_into_frac("):
        c.require(term not in vec + src, "Unexpected lifetime conversion " + term)
    for term in ("backing", "support", "saved_tail", "borrow_end_token", "foreach("):
        c.require(term not in route, "The slot request unexpectedly depends on " + term)
    for term in ("support", "backing", "trade", "fund", "unsafe"):
        c.require(term not in worker.split(scoped_slot.CALL)[0] + lender, "Review the ordinary caller " + term)
    owner = section(src, "pred_ctor contents<", ";")
    c.require("lifetime_token" not in owner and "array_at_lft(" in owner and "foreach(" in owner,
              "Review ordinary receiver")
    c.require("loan == " + lifetime + " &*&" in push and "assert k == " + lifetime + ";" in push
              and scoped_slot.CALL in worker and REPLACE in worker, "Review call lifetimes")
    activate = section(vec, "lem activate_slot<T>", "\n}")
    c.require("lifetime_token(k)" not in activate and "lifetime_inclusion(" not in activate, "Review closed conversion")

    hits = scoped_slot.visit_counter(tree, log, vec, src)
    unwind = int(mode == "unwind")
    for name, markers in (
        ("narrow", ("open Frame();", "open sep(state, guard)();", "foreach_append(xs, [later]);",
                    "assert *x |-> v &*& Vec(t, v, id, p, cap, n)", "start(k, k,")),
        ("start", ("open_full_borrow_strong_(k, sep(state, E));", "close request(")),
        ("cancel", ("close sep(state, E)();", "close_full_borrow_strong_();")),
        ("lend_slot", ("ghost_cell_mutate(key, some(value));", "close sep(cell, E)();",
                       "assert points_to_at_lft(id.lft, slot, ?later);", "close sep(state, E)();",
                       "close_full_borrow_strong_();")),
        ("forget", ("ghost_cell_mutate(key, some(later));", "close_full_borrow_strong_();")),
        ("fund", ("let f = lifetime_token_trade(r, q, storage);",)),
    ):
        for marker in markers:
            hits(VEC, section(vec, "lem " + name + "<", "\n}"), marker, 1)
    for marker, count in (
        ("open_points_to_at_lft(p, f);", 2), ("lend_zst(storage, p);", 2),
        ("close_points_to_at_lft(p);", 4), ("move_zst_cell('static, storage, p);", 2),
        ("assert points_to_at_lft(storage, p, later);", 4), ("full_borrow_implies(k, src, dst);", 1),
        ("full_borrow_split(k, owned, held);", 1), ("leak full_borrow(k, held);", 1),
    ):
        hits(VEC, activate, marker, count)
    for marker in ("narrow(k, _t, self, f);", "assert ret == Result::Err(value)", "assert ret == Result::Ok(slot);",
                   PUBLIC.replace("'a", "k"), segment.FORGET.replace("'a", "k"), elided.SLOT.replace("'a", lifetime)):
        hits(VEC, push, marker, 1)
    hits(VEC, push, "cancel(k, _t, self);", unwind, 1)
    hits(VEC, push, handoff.GIVE, 3)
    for panic in (True, False):
        post = partition.post(closed.method(Path("verified", VEC).read_text(), c.POP), panic)
        hits(VEC, closed.method(vec, c.POP), post, unwind if panic else 2)

    for marker in ("borrow(k, sep(vec::segment(", "vec::start(k, k,", "end_lifetime(local);",
                   "borrow_end(k, sep(vec::segment(", "open vec::segment::<T, A>("):
        hits(CLIENT, src, marker, 1)
    for body in (lender, worker):
        c.require("unsafe" not in body, "Review safe caller")
        hits(CLIENT, body, "begin_child('a, t, x, _q_a/2);", 1)
        hits(CLIENT, body, "vec::cancel(duration0, t, x);", unwind)
        hits(CLIENT, body, "                recover_child('a, t, x);", unwind)
    for marker in ("vec::cancel(k0, currentThread, x);", "open_full_borrow(available/2, k0, outer);", closed_slot.FUND):
        hits(CLIENT, worker, marker, 1)
    hits(CLIENT, worker, "let_lft 's = k0;", 3)
    hits(CLIENT, worker, "let_lft 'u = j;", 6)
    for marker in ("close_lifetime_intersection_token(part, k0, j0);", "borrow(j, sep(cell, guard));",
                   ACTIVATE, "assert 'u == j;", "open_full_borrow(part/2, 'u, direct);", "assert *slot |-> supplied;"):
        hits(CLIENT, worker, marker, 2)
    hits(CLIENT, worker, "assert lifetime_token(func_lft);", 1, 2 * (1 + unwind))
    for marker in ("ghost_cell_mutate(key, some(next));", "close_full_borrow(direct);", "end_lifetime(j0);",
                   "borrow_end(j, sep(cell, guard));", closed_slot.REPAY, "close_full_borrow(outer);",
                   "assert [available]lifetime_token(k0);", "assert points_to_at_lft(id.lft, p + n, next);",
                   "close vec::final_input("):
        hits(CLIENT, worker, marker, 2 * (1 + unwind))
    for marker in ("assert [share]lifetime_token(k0);", "//@ recover_child('a, t, x);"):
        hits(CLIENT, worker, marker, 3 * (1 + unwind))
    for marker in ("assert pair.original == value;", "assert pair.popped == Option::Some(replacement);",
                   "assert answer.original.ptr == view.ptr;", "close <Loan<'a, T, A>>.own(t, answer.original);"):
        hits(CLIENT, lender, marker, 1)
    print("Checked public bodies, prototypes, nine accessors and nested replacement in", tree)


def compare(panic):
    partition.compare(panic, check_trip=scoped_slot.drops)
    caller_regions.compare(panic)
    caller_regions.overlap(panic, CLIENT, replacement=REPLACE)


if __name__ == "__main__":
    scoped_slot.run(vector=vector, client=client, controls=controls, mutate=mutate, request=REQUEST,
                    select=selected, compare=compare, label="Nested replacement")
