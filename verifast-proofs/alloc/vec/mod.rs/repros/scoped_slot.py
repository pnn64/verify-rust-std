"""Check one shared permission for exact replacement and unrestricted reference use."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import resource
import shutil
import sys
import tempfile
import time

import check as c
from functional import GHOST
from indexed import change, section
from repros import caller_regions, closed, elided, frame, handoff, partition, prepaid, segment

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT = partition.CLIENT
REQUEST = segment.REQUEST.replace(", ?tag", "")
CALL = "x.push_within_capacity/*@::<T, A, 's>@*/(supplied_value)"
ACTIVATE = "vec::activate_slot(k0, id.lft, cap, func_lft, 1/2, t, slot, key);"
ACCESS = "vec::access_slot(k0, t, slot, key);"
RELEASE = "vec::release_slot(k0, t, slot, key);"
REPAY = "borrow_end(k0, vec::support::<T>(id.lft, cap, func_lft, 1/2));"
PUBLIC = "as_reference(k, _t, slot, key0);"
GRANT = "activate_slot('a, id.lft, cap, cover, f, _t, slot, key0);"


def untag(code):
    return re.sub(r", (?:\?tag|tag(?:: i32)?)\b", "", code)


def rules():
    base = (segment.HERE / "segment.rs").read_text().split("/*@\n")[1].removesuffix("@*/\n")
    head, tail = base.split("// Keep the prefix")
    head = head.split("// One conversion")[0]
    head = head.replace("permit::<T>(id.lft, cap, n, tag) &*& ", "")
    head = change(head, "    permit::<T>(id.lft, cap, n, tag) &*&\n", "")
    tracked = (segment.HERE / "tracked.rs").read_text()
    cell = section(tracked, "pred_ctor tracked<T>", ";")
    forget = section(tracked, "// Forget the value", "\n}")
    body = (HERE / "scoped_slot.rs").read_text().split("/*@\n")[1].split("@*/")[0]
    # The public proof retains the support independently of the segment.
    tail = "// Keep the prefix" + tail
    tail = change(tail, "x: *Vec<T, A>)", "x: *Vec<T, A>, r: lifetime_t, f: real)")
    tail = change(tail, "?free) &*& backing::<T>(id.lft, cap)();", "?free) &*& support::<T>(id.lft, cap, r, f)();")
    tail = change(tail, "        request(k,", "        full_borrow(k, support::<T>(id.lft, cap, r, f)) &*&\n        request(k,")
    tail = frame.span(tail, "    open backing::<T>", "    let key =", """    let guard = support::<T>(id.lft, cap, r, f);
""")
    tail = frame.span(tail, "        pred Frame()", "        close Frame();", """        pred Frame() =
            array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
            saved_tail(id.lft, p, n, cap, rest);
        close sep(state, guard)();
""")
    tail = change(tail, "(Frame, state,", "(Frame, sep(state, guard),")
    tail = change(tail, "            open Frame();", "            open Frame();\n            open sep(state, guard)();")
    tail = change(tail, "            open permit::<T>(id.lft, cap, n, tag);\n", "")
    tail = change(tail, "            close exists(tag);", "            close exists(f);\n            close exists(r);")
    tail = change(tail, "    start(k, k,", "    full_borrow_split(k, state, guard);\n    start(k, k,")
    # Here k is the actual duration of this push call, even when
    # the caller will recover a longer parent after using the slot.
    c.require(head.count("lifetime_inclusion(k, r) == true") == 2, "Review child duration")
    head = head.replace("lifetime_inclusion(k, r) == true", "k == r")
    return untag(head) + cell + "\n\n" + forget + "\n\n" + body, untag(tail)


def vector(code):
    main, tail = rules()
    code = frame.span(code, "// Close an unchanged receiver", "lem Vec_send<T, A>", main + "\n\n")
    code += "\n/*@\n" + tail + "@*/\n"
    code = frame.span(code, "// Activate the reference", "// Keep the prefix separate", "")
    old = closed.method(code, c.PUSH)
    new = untag(segment.push(old))
    new = change(new, "full_borrow(k0, current(currentThread, p + n, key))",
                 "lifetime_inclusion(lft_of_type::<A>(), id.lft) == true &*&\n            full_borrow(k0, tracked(currentThread, id.lft, p + n, key))")
    new = change(new, segment.NARROW, """open backing::<T>(id.lft, cap)();
        open exists::<lifetime_t>(?cover);
        open exists::<real>(?f);
        narrow('a, _t, self, cover, f);""")
    new = change(new, "current(_t, slot, key0)", "tracked(_t, id.lft, slot, key0)")
    new = change(new, segment.FORGET, GRANT + "\n                    as_reference('a, _t, slot, key0);")
    new = change(new, "//@ " + handoff.GIVE, "//@ Vec_inv();\n        //@ " + handoff.GIVE)
    new = re.sub(r"(?m)^( +)ghost_cell_leak::<option<T>>\(key0\);$",
                 r"\g<0>\n\1leak full_borrow('a, support::<T>(id.lft, cap, cover, f));", new)
    c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed executable push")
    return change(code, old, new)


def client(code):
    # Share the previous child duration and recovery proof, removing
    # the deposit from the state and both postconditions.
    child = (segment.HERE / "segment_client.rs").read_text()
    child = change(child, " &*&\n        vec::permit::<T>(id.lft, cap, n, ?tag);", ";")
    child = change(child, " vec::permit::<T>(id.lft, cap, n, tag) &*&", "")
    child = change(untag(child), "pred child<", "pred saved(k: lifetime_t;) = lifetime_token(k);\n\npred child<")
    child = child.replace("vec::request(r,", "vec::request(k,").replace("vec::start(r, k,", "vec::start(k, k,")
    child = change(child, "vec::request(k, t, x, v, id, p, cap, n, spare, ?k,", "vec::request(?k, t, x, v, id, p, cap, n, spare, k,")
    child = change(child, "spare, k, q, ?key) &*&", "spare, k, q/2, ?key) &*& [q/2]lifetime_token(k) &*&")
    child = change(child, "vec::start(k, k,", "close [q/2]saved(k);\n    vec::start(k, k,")
    child = change(child, "vec::start(k, k, t, x, v, id, p, cap, n, spare, key);", "vec::start(k, k, t, x, v, id, p, cap, n, spare, key);\n    open [q/2]saved(k);")
    child = change(child, "    ens [q]lifetime_token(r) &*&", "    ens [q]lifetime_token(r) &*& [_]lifetime_dead_token(k) &*&")
    source = (HERE / "scoped_slot.rs").read_text()
    code = frame.span(code, "/*@\n// One half", "pub(crate) fn round_trip", child + "\n")
    for name in ("round_trip", "keep_prefix"):
        old = prepaid.method(code, name)
        x = "x" if name == "round_trip" else "view.ptr"
        new = change(old, "    open_full_borrow(_q_a, 'a, receiver);",
                     "    lifetime_token_inv('a);\n    open_full_borrow(_q_a/2, 'a, receiver);")
        req = f"vec::request('a, currentThread, {x}, v, id, p, cap, n, spare, k0, share, key)"
        end = req.replace("vec::request", "child")
        req = req.replace("request('a,", "request(k0,").replace("k0, share,", "k0, share/2,") + " &*& [share/2]lifetime_token(k0)"
        inputs = end.replace("k0, share, key", "?k0, ?share, ?key") + " &*&\n    " + req
        new = change(new, "?spare) &*&", "?spare) &*&\n    " + inputs + " &*&")
        new = change(new, "ens thread_token(currentThread) &*& *", "ens thread_token(currentThread) &*& [share]lifetime_token('a) &*& *")
        new = change(new, "    if h == 1 {\n        header", "    if h == 1 {\n        " + req + " &*&\n        " + end + " &*&\n        header")
        new = change(new, "        h == 1/2 &*& n < cap", "        [share]lifetime_token('a) &*& h == 1/2 &*& n < cap")
        new = change(new, "    let outcome = call();", "    begin_child('a, t, x, _q_a/2);\n    let outcome = call();")
        restore = "vec::restore_header(x, 1, v0);"
        new = change(new, restore, restore + "\n                assert vec::request(?duration0, t, x, _, _, _, _, _, _, _, _, _);\n                vec::cancel(duration0, t, x);\n                recover_child('a, t, x);")
        if name == "round_trip":
            new = frame.span(new, "    match x.push_within_capacity", "            //@ close vec::final_input", source.split("// EXCHANGE\n")[1])
        else:
            new = returning(new)
        code = change(code, old, new)
    return code


def returning(new):
    new = change(new, "-> Returned<T, Option<T>>", "-> Returned<Loan<'a, T, A>, Returned<T, Option<T>>>")
    new = change(new, "result.original == value &*& result.popped == Option::Some(replacement)",
                 "result.original.ptr == view.ptr &*& result.popped.original == value &*& result.popped.popped == Option::Some(replacement)")
    new = change(new, "returning(pair) => {", "returning(answer) => {\n            let pair = answer.popped;")
    new = change(new, "    leak full_borrow('a, receiver);", """    match outcome {
        returning(answer) => {
            assert answer.original.ptr == view.ptr;
            close <Loan<'a, T, A>>.own(t, answer.original);
            close <returned::Returned<Loan<'a, T, A>, returned::Returned<T, std::option::Option<T>>>>.own(t, answer);
        }
        unwinding => { leak full_borrow('a, receiver); }
    }""")
    call = "round_trip/*@::<T, A, 'a>@*/(view.ptr, value, replacement)"
    return change(new, call, "let popped = " + call + ";\n    Returned { original: view, popped }")


def controls(lifetime):
    retain = {
        "decrement", "read", "none", "empty", "capacity", "write", "increment", "slot", "reference",
        "other", "prefix", "tail", "zst", "maxpop", "static", "second_access", "whole_pop", "wrong_last",
        "panic_last", "short_pop", "wrong_slot", "wrong_panic", "panic_join", "header", "short_push",
        "omit", "no_cancel", "prefix_owner", "no_append", "no_split", "no_join", "stale_tail", "old_prefix",
        "no_mark", "take_prefix", "take_tail", "take_end", "again", "early_end", "child_header", "wrong_key",
        "lost_fraction",
    }
    for label, fn, edits, proto, reason in segment.controls(lifetime):
        if label in retain:
            retain.remove(label)
            # Both paths now need the entire spare array at the first
            # restoration assertion. Check its length and contents.
            if label in ("panic_join", "no_join"):
                values = "free)" if label == "no_join" else "(h = 1 ? dummy : cons(some(replacement), tail(dummy)))"
                reason = ("No matching heap chunks: array_at_lft_<T>(get_std::alloc::alloc_id_t_lft(id), "
                          "ptr_add_(p, n, T_typeid), (cap - n), " + values)
            yield label, fn, [(untag(a), untag(b)) for a, b in edits], proto, reason
    c.require(not retain, "Missing controls " + str(retain))
    trip, outer = "round_trip", "keep_prefix"
    start = "borrow(k0, guard);"
    recover = "recover_child('a, t, x);"
    line = "\n                //@ "
    # Retain a live token to isolate the missing slot on a second use.
    half = line.join(("assert [?available]lifetime_token(k0);", "close [available/2]saved(k0);",
                      ACCESS, "open [available/2]saved(k0);", ""))
    missing = "No matching heap chunks: "
    for label, fn, proto, old, new, reason in (
        ("wrong_duration", trip, False, CALL, CALL.replace("'s", "'a"), "Cannot prove k0 = lft_of('a_typeid)"),
        ("too_long", trip, False, CALL, CALL.replace("'s", "'static"), "Cannot prove k0 = lft_of('static_typeid)"),
        ("no_child", trip, False, "let_lft 's = k0;", "let_lft 's = func_lft;", "Cannot prove k0 = lft_of(typeid_of_lft(func_lft))"),
        ("no_backing", c.PUSH, True, GRANT.replace("'a", "k"), "", missing + "vec::active_slot<T>("),
        ("no_forget", c.PUSH, True, PUBLIC, "", missing + "full_borrow("),
        ("take_support", "lend_slot", False, "let slot = p + n;", "assert full_borrow(k, support::<T>(id.lft, cap, r, q));\n    let slot = p + n;", missing + "full_borrow("),
        ("early", trip, False, start, "assert *x |-> _;" + line + start, "points_to_<vec::Vec<T, A>>("),
        ("early_slot", trip, False, ACCESS, "assert *slot |-> _;" + line + ACCESS, "points_to_<T>("),
        ("double", trip, False, ACCESS, ACCESS + line + ACCESS, missing + "[_]lifetime_token(k0)"),
        ("second_with_token", trip, False, ACCESS, half + ACCESS, missing + "vec::active_slot<T>("),
        ("other_token", trip, False, ACCESS, ACCESS.replace("(k0,", "(func_lft,"), missing + "vec::active_slot<T>("),
        ("no_bound", trip, False, "lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);",
         "assert true;", "Cannot prove lifetime_inclusion("),
        ("parent", trip, False, "lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);",
         "lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);", "Cannot prove lifetime_inclusion("),
        ("missing_trade", "release_slot", False, "lifetime_token_trade_back(f, live);", "", missing + "[q]lifetime_token(k)"),
        ("stale", "release_slot", False, "ghost_cell_mutate(key, some(later));", "", "Cannot prove that 'dummy' is not an instance of constructor 'none'"),
        ("no_child_support", trip, False, start, "assert true;", missing + "full_borrow(k0, vec::support("),
        ("no_activation", trip, False, ACTIVATE, "assert true;", missing + "vec::active_slot<T>("),
        ("unpaid", trip, False, REPAY, "assert true;", missing + "[_]vec::support("),
        ("early_repayment", trip, False, RELEASE, RELEASE + line + REPAY, missing + "[_]lifetime_dead_token(k0)"),
        ("still_open", trip, False, RELEASE, "assert true;", missing + "vec::active_slot<T>("),
        ("not_static", "activate_slot", False, "static_outlives(k);", "", "Cannot prove lifetime_inclusion("),
        ("no_coverage", "activate_slot", False, "frac_borrow_lft_incl(k, f, r);", "", "Cannot prove lifetime_inclusion(k, r)"),
        ("require_parent", trip, False, ACCESS,
         "if std::mem::size_of::<T>() != 0 && !lifetime_inclusion('static, id.lft) { "
         "assert lifetime_inclusion('a, id.lft) == true; }" + line + ACCESS,
         "Cannot prove lifetime_inclusion(lft_of('a_typeid)"),
        ("zst_in", "access_slot", False, "move_zst_cell(storage, k, p);", "", missing + "[f]lifetime_token(storage)"),
        ("zst_out", "release_slot", False, "move_zst_cell(k, storage, p);", "", missing + "points_to_at_lft<T>("),
        ("use_without_token", "access_slot", False, "open_full_borrow(q/2, k, tracked(t, storage, p, key));",
         "open_full_borrow(q, k, tracked(t, storage, p, key));", missing + "[(q * 1/2)]lifetime_token(k)"),
        ("no_conversion", "as_reference", False, "forget_value(k, storage, t, p, key);", "", missing + "full_borrow("),
        ("after_public", c.PUSH, True, PUBLIC, PUBLIC + "\n                    access_slot(k, _t, slot, key0);",
         missing + "vec::active_slot<T>("),
        ("after_access", trip, False, ACCESS, half + "vec::as_reference(k0, t, slot, key);",
         missing + "vec::active_slot<T>("),
        ("old_value", trip, False, "assert points_to_at_lft(id.lft, p + n, next);",
         "assert points_to_at_lft(id.lft, p + n, supplied);", "Cannot prove item == value"),
        ("no_recovery", trip, False, "    //@ " + recover, "    //@ assert true;", "No matching heap chunks: [share0]lifetime_token(lft_of('a_typeid))"),
        ("cancelled", trip, False, "vec::cancel(k0, currentThread, x);", "assert true;", "No matching heap chunks: [share0]lifetime_token(k0)"),
        ("lost_unwind", outer, True, "vec::cancel(duration0, t, x);", "", "No matching heap chunks: [(_q_a * 1/2)]lifetime_token(k)"),
        ("wrong_answer", outer, True, "assert pair.original == value;", "assert pair.original == replacement;", "Cannot prove get_returned::Returned_original(get_returned::Returned_popped(answer)) = replacement"),
        ("lost_parent", outer, True, "close <Loan<'a, T, A>>.own(t, answer.original);",
         "leak full_borrow('a, receiver);", "No matching heap chunks: own(round_trip::Loan_type_info("),
    ):
        yield label, fn, [(old, new)], proto, reason


def mutate(case):
    label, fn, edits, _, _ = case
    if fn not in ("activate_slot", "access_slot", "release_slot", "as_reference"):
        return segment.mutate(case)
    tree = Path("bad_" + label)
    shutil.copytree("partition_unwind", tree)
    path = tree / VEC
    source = path.read_text()
    rule = section(source, "lem " + fn + "<", "\n}")
    ((old, new),) = edits
    path.write_text(change(source, rule, change(rule, old, new)))
    c.audit_assumptions(str(tree))
    return tree, "vec::" + fn


def visit_counter(tree, log, vec, src):
    def hits(file, body, marker, *counts):
        source = vec if file == VEC else src
        c.require(body.count(marker) == len(counts), "Review " + marker)
        for found, count in zip(re.finditer(re.escape(marker), body), counts):
            line = source.count("\n", 0, source.index(body) + found.start()) + 1
            site = re.escape(f"{tree}/{file}({line},")
            n = len(re.findall(site + r"[\d,-]+\): Executing statement", log))
            c.require(n == count, f"Review {tree}/{file} line {line}, got {n} visits instead of {count}")
    return hits


def selected(tree, log, lifetime):
    mode = tree.split("_")[-1]
    partition.check_selection(log, mode)
    for fn in ("narrow", "start", "cancel", "forget_value", "as_reference", "access_slot", "release_slot"):
        c.check_body(log, "vec::" + fn, safe=False)
    for fn in ("begin_child", "recover_child"):
        c.check_body(log, "round_trip::" + fn, safe=False)
    vec = Path(tree, VEC).read_text()
    src = Path(tree, CLIENT).read_text()
    push = closed.method(vec, c.PUSH)
    owner = section(src, "pred_ctor contents<", ";")
    small = section(vec, "pred_ctor segment<T, A>", "// Forget the value")
    small += section(vec, "lem lend_slot<", "\n}")
    for term in ("backing", "permit", "support", "deposit", "borrow_end_token", "saved_tail", "foreach("):
        c.require(term not in small + push.split("safety_proof {")[0], "Review slot scope " + term)
    # Only the successful path constructs support. Storage access and
    # closing use the reference fraction alone.
    c.require("support" not in src.split(CALL)[0] + owner and "support" not in src.split("fn keep_prefix<")[1],
              "Support must not enter the caller precondition, outer lender or ordinary view")
    for term in ("func_lft", "Allocator", "support", "Vec(", "lft_of_type"):
        c.require(term not in section(vec, "lem as_reference<", "lem Vec_send<"), "Review independent slot use " + term)
    for term in ("backing", "deposit", "perform(", "prepare(", "settle("):
        c.require(term not in src, "Unexpected storage support or adapter " + term)
    c.require("lifetime_token" not in owner and "array_at_lft(" in owner and "foreach(" in owner,
              "Review ordinary receiver")
    c.require("loan == " + lifetime + " &*&" in push and "assert k == " + lifetime + ";" in push
              and CALL in src, "Review push region")
    unwinds = int(mode == "unwind")

    hits = visit_counter(tree, log, vec, src)
    for fn, items in (
        ("narrow", ("open Frame();", "assert *x |-> v &*& Vec(t, v, id, p, cap, n)",
                    "foreach_append(xs, [later]);", "full_borrow_split(k, state, guard);", "start(k, k,")),
        ("start", ("close request(",)),
        ("cancel", ("close_full_borrow_strong_();",)),
        ("lend_slot", ("ghost_cell_mutate(key, some(value));", "assert points_to_at_lft(id.lft, slot, ?later);",
                       "close_full_borrow_strong_();")),
        ("forget_value", ("ghost_cell_mutate(key, some(later));",)),
        ("activate_slot", ("static_outlives(k);", "frac_borrow_lft_incl(k, f, r);", "lifetime_inclusion_trans(k, r, storage);")),
        ("as_reference", ("forget_value(k, storage, t, p, key);", "lend_zst(k, storage, t, p);",
                          "full_borrow_at_lft_to_full_borrow(k, storage, t, p);")),
        ("access_slot", ("open_full_borrow(q/2, k, tracked(t, storage, p, key));",)),
        ("release_slot", ("close_points_to_at_lft(p);", "lifetime_token_trade_back(f, live);")),
    ):
        for marker in items:
            hits(VEC, section(vec, "lem " + fn + "<", "\n}"), marker, 1)
    for name, marker, count in (
        ("activate_slot", "close active_slot(storage, k, t, p, key, value);", 3),
        ("access_slot", "let f = lifetime_token_trade(k, q/2, live);", 2),
        ("access_slot", "open_points_to_at_lft(p, f);", 2),
        ("release_slot", "ghost_cell_mutate(key, some(later));", 2),
        ("release_slot", "close_full_borrow(tracked(t, storage, p, key));", 2),
    ):
        hits(VEC, section(vec, "lem " + name + "<", "\n}"), marker, count)
    for marker in ("narrow(k, _t, self, cover, f);", "assert ret == Result::Err(value)", "assert ret == Result::Ok(slot);",
                   PUBLIC, GRANT.replace("'a", "k"), elided.SLOT.replace("'a", lifetime)):
        hits(VEC, push, marker, 1)
    hits(VEC, push, "cancel(k, _t, self);", unwinds, 1)
    hits(VEC, push, handoff.GIVE, 3)
    for unwind in (True, False):
        post = partition.post(closed.method(Path("verified", VEC).read_text(), c.POP), unwind)
        hits(VEC, closed.method(vec, c.POP), post, unwinds if unwind else 2)

    for marker in ("borrow(k, vec::segment(", "vec::start(k, k,", "end_lifetime(local);",
                   "borrow_end(k, vec::segment(", "open vec::segment::<T, A>("):
        hits(CLIENT, src, marker, 1)
    outer, trip = (prepaid.method(src, name) for name in ("keep_prefix", "round_trip"))
    for body in (outer, trip):
        c.require("unsafe" not in body, "Review safe caller")
        hits(CLIENT, body, "begin_child('a, t, x, _q_a/2);", 1)
        hits(CLIENT, body, "vec::cancel(duration0, t, x);", unwinds)
        hits(CLIENT, body, "                recover_child('a, t, x);", unwinds)
    for marker in ("vec::cancel(k0, currentThread, x);", "lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);"):
        hits(CLIENT, trip, marker, 1)
    for marker in ("borrow(k0, guard);", ACTIVATE, "assert vec::active_slot(id.lft, k0, t, slot, key, supplied);",
                   ACCESS, "assert *slot |-> supplied;", RELEASE, "assert vec::active_slot(id.lft, k0, t, slot, key, next);"):
        hits(CLIENT, trip, marker, 3)
    hits(CLIENT, trip, "let_lft 's = k0;", 3)
    for marker in ("assert [share]lifetime_token(k0);", "//@ recover_child('a, t, x);"):
        hits(CLIENT, trip, marker, 4 * (1 + unwinds))
    for marker in (REPAY, "assert lifetime_token(func_lft);", "assert points_to_at_lft(id.lft, p + n, next);",
                   "close vec::final_input("):
        hits(CLIENT, trip, marker, 3 * (1 + unwinds))
    for marker in ("assert pair.original == value;", "assert pair.popped == Option::Some(replacement);",
                   "assert answer.original.ptr == view.ptr;", "close <Loan<'a, T, A>>.own(t, answer.original);"):
        hits(CLIENT, outer, marker, 1)
    print("Checked both public prototypes and bodies, nine accessors and return of the ordinary loan in", tree)


def verify(panic, request, select):
    tree = "partition_" + panic
    shutil.copytree("partition", tree)
    if panic == "abort":
        c.abort_outcomes(tree, (VEC, 4), (RAW, 3), (CLIENT, 2))
    else:
        c.import_constant(tree)
    lifetime = handoff.bind(tree, panic, (), request)
    flags = c.ABORT if panic == "abort" else c.UNWIND
    log = c.run("VeriFast " + tree, [*frame.VF, *flags, "-verbose", "1", tree + "/lib.rs"])
    select(tree, log, lifetime)
    print(log.strip().splitlines()[-1])
    return lifetime


def drops(body, panic):
    # Three Option<T> locals transfer the two inputs and the displaced
    # value. On push cleanup pending holds the replacement. On pop
    # cleanup the displaced value is dropped before the empty options.
    def local(name):
        place, = re.findall(r"debug " + name + r" => (_\d+);", body)
        return place
    a, b, out = (local(name) for name in ("input", "pending", "out"))
    for method, count in (("take", 4), ("unwrap", 3)):
        c.require(body.count(f"Option::<T>::{method}(") == count, "Review " + method)
    normal = re.findall(r"^    bb\d+: \{\n(?:        [^\n]*\n)*?        drop\((_\d+)\)", body, re.M)
    c.require(normal == [out, out, out, b, a], "Review normal drops")
    if panic == "unwind":
        chain = re.findall(r"    (bb\d+) \(cleanup\): \{\s*drop\((_\d+)\) -> \[return: (bb\d+), unwind terminate\(cleanup\)\];", body)
        c.require(len(chain) == 4 and [x[1] for x in chain[1:]] == [out, b, a]
                  and "debug original => " + chain[0][1] + ";" in body, "Review cleanup locals")
        for (block, _, to), (following, _, _) in zip(chain, chain[1:]):
            c.require(to == following, "Broken cleanup chain at " + block)
        for fn, block in ((c.POP, chain[0][0]), (c.PUSH, chain[1][0])):
            c.require(re.search(rf"::{fn}\(.*?unwind: {block}\];", body), "Review cleanup of " + fn)
        c.require(re.search(rf"{chain[-1][2]} \(cleanup\): \{{\s*resume;", body)
                  and body.count("drop(") == 9, "Review cleanup exit")
    else:
        c.require("cleanup" not in body, "Unexpected abort cleanup")


def compare(panic):
    partition.compare(panic, check_trip=drops)
    caller_regions.compare(panic)
    caller_regions.overlap(panic, CLIENT)


def run(*, vector, client, controls, mutate, request, select, compare, label):
    sys.stdout.reconfigure(line_buffering=True)
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix="vf-scoped-slot-") as work:
        os.chdir(work)
        c.prepare()
        partition.build()
        for file, edit in ((VEC, vector), (CLIENT, client)):
            path = Path("partition", file)
            path.write_text(edit(path.read_text()))
        c.audit_assumptions("partition")
        print("Checking the original public push signature and ordinary caller in one pass without -allow_assume.")
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(verify, "abort", request, select)
            unwind = pool.submit(verify, "unwind", request, select)
            abort.result()
            cases = list(controls(unwind.result()))
            c.require(len(set(case[0] for case in cases)) == len(cases), "Duplicate control")
            first = pool.submit(compare, "abort")
            jobs = [pool.submit(compare, "unwind")]
            jobs.extend(pool.submit(partition.reject, case, prepare=mutate) for case in cases)
            first.result()
            jobs.append(pool.submit(partition.bad_refinement))
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(f"{label} passed, {len(cases)} VeriFast controls, four borrow errors and one negative refinement "
          f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB")


def main():
    run(vector=vector, client=client, controls=controls, mutate=mutate, request=REQUEST,
        select=selected, compare=compare, label="One-pass loan recovery")


if __name__ == "__main__":
    main()
