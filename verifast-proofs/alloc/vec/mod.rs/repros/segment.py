"""One public and local slot protocol with the prefix and spare tail outside push."""

from pathlib import Path
import re
import shutil

import check as c
from functional import GHOST
from indexed import change, section
from repros import closed, closed_slot, elided, frame, handoff, partition, prepaid, scoped_entry as scoped

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT, HEADER = prepaid.CLIENT, prepaid.HEADER
REQUEST = "request(?loan, currentThread, self, v, id, p, cap, n, spare, ?tag, ?k0, ?frac, ?key)"
NARROW = "narrow('a, _t, self);"
CANCEL = "cancel('a, _t, self);"
FORGET = "forget('a, _t, slot, key0);"
ACTIVATE = "activate_slot(k, id.lft, cap, tag, t, slot, true, key);"


def push(old):
    new = change(old, "?spare) &*& <T>.own(currentThread, value);",
                 "?spare) &*&\n        " + REQUEST + " &*& <T>.own(currentThread, value);")
    after = REQUEST.replace("?", "")
    new = frame.span(new, "    ens 0 <= n", "    @*/", """    ens 0 <= n &*& thread_token(currentThread) &*&
        if n == cap {
            """ + after + """ &*&
            *self |-> v &*& Vec(currentThread, v, id, p, cap, n) &*&
            array_at_lft_(id.lft, p + n, 0, spare) &*&
            result == Result::Err(value) &*& <T>.own(currentThread, value)
        } else {
            n < cap &*& result == Result::Ok(p + n) &*&
            [frac]lifetime_token(k0) &*& [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
            full_borrow(k0, current(currentThread, p + n, key))
        };
""")
    new = change(new, "    on_unwind_ens\n", "    on_unwind_ens\n        " + after + " &*&\n")
    new = frame.span(new, "        split_spare(id.lft,", "                close <std::result::Result", """        open_points_to(&(*self).buf);
        close_points_to(self);
        """ + NARROW + """
        assert request('a, _t, self, v0, id, p, cap, n, ?first, ?tag, ?duration, ?amount, ?key0);
        let outcome = call();
        match outcome {
            unwinding => {
                restore_header(self, 1, v0);
                assert *self |-> v0 &*& Vec(_t, v0, id, p, cap, n) &*&
                    array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, first);
                """ + CANCEL + """
                ghost_cell_leak::<option<T>>(key0);
            }
            returning(ret) => {
                if n == cap {
                    assert ret == Result::Err(value) &*& <T>.own(_t, value);
                    assert *self |-> v0 &*& Vec(_t, v0, id, p, cap, n) &*& array_at_lft_(id.lft, p + n, 0, spare);
                    """ + CANCEL + """
                    ghost_cell_leak::<option<T>>(key0);
                } else {
                    let slot = p + n;
                    assert ret == Result::Ok(slot);
                    assert full_borrow('a, current(_t, slot, key0));
                    """ + FORGET + """
                    close_ref_mut_own::<'a, T>(_t, slot);
                }
""")
    return change(new, "        // SAFETY: We just wrote", "        //@ " + handoff.GIVE + "\n        // SAFETY: We just wrote")


def forget_rule():
    forget = section((handoff.HERE / "handoff.rs").read_text(), "// An arbitrary Rust caller", "\n}")
    forget = forget.replace("ghost_cell::<T>(key, ?value)", "ghost_cell::<option<T>>(key, some(?value))")
    forget = forget.replace("ghost_cell::<T>(key, value)", "ghost_cell::<option<T>>(key, some(value))")
    forget = forget.replace("ghost_cell_mutate(key, later)", "ghost_cell_mutate(key, some(later))")
    forget = forget.replace("ghost_cell_leak::<T>(key)", "ghost_cell_leak::<option<T>>(key)")
    return forget


def vector(code):
    rules = (HERE / "segment.rs").read_text().split("/*@\n")[1].removesuffix("@*/\n")
    rules, narrow = rules.split("// Keep the prefix")
    code += "\n/*@\n// Keep the prefix" + narrow + "@*/\n"
    previous = (handoff.HERE / "handoff.rs").read_text()
    permit = section(previous, "pred permit<", ";\n")
    forget = forget_rule()
    code = frame.span(code, "// This is the successful push proof", "lem Vec_send<T, A>",
                      permit + "\n" + rules + "\n" + forget + "\n\n")
    c.require(code.count("[1/2]ghost_cell(key, v);") == 2, "Review tracked borrow")
    code = code.replace("[1/2]ghost_cell(key, v);", "[1/2]ghost_cell::<option<T>>(key, some(v));")
    old = closed.method(code, c.PUSH)
    new = push(old)
    c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed executable push")
    return change(code, old, new)


def client(code):
    # The existing adapter supplies the call token and the permit.
    # Seal the end token outside push, then discharge it before pop or
    # after restoring the header on the push unwind path.
    for name in ("round_trip", "keep_prefix", "perform"):
        old = prepaid.method(code, name)
        inside = name == "perform"
        life, x, p = ("'s", "(p as *Vec<T, A>)", "base") if inside else ("'a", "x", "p")
        req = f"vec::request({life}, currentThread, {x}, v, id, {p}, cap, n, spare, tag, k0, share, key)"
        child = req.replace("vec::request", "child")
        opened = req.replace("tag, k0, share, key", "?tag, ?k0, ?share, ?key")
        header = f"vec::request({life}, currentThread, {x}, id, {p}, cap, n, tag, false, 1, nil, nil)"
        begin = f"close vec::request({life}, t, x, aid0, p0, cap0, n0, tag, false, 1, nil, nil);"
        q = "1/8" if inside else "_q_a/2"
        new = change(old, begin, f"begin_child({life}, t, x, {q});")
        new = change(new, "    " + begin.replace("close ", "open ") + "\n", "")
        new = change(new, f"[?share]lifetime_token({life}) &*& 0 < share &*& share < 1 &*&\n    ", "")
        new = change(new, header.replace("tag,", "?tag,") + " &*&", "")
        new = change(new, "?spare) &*&", "?spare) &*&\n    " + opened + " &*&\n    " + child + " &*&")
        new = change(new, "on_unwind_ens " + header + f" &*&\n    [share]lifetime_token({life}) &*&", "on_unwind_ens")
        new = change(new, "    if h == 1 {\n        header", """    if h == 1 {
        """ + req + " &*&\n        " + child + " &*&\n        header")
        perm = "vec::permit::<T>(id.lft, cap, n, tag)"
        new = change(new, "        h == 1/2 &*& n < cap", f"""        {perm} &*& [share]lifetime_token({life}) &*&
        h == 1/2 &*& n < cap""")
        new = change(new, "ens " + header, "ens " + perm)
        restore = "vec::restore_header(x, 1, v0);"
        new = change(new, restore, restore + f"""
                vec::cancel({life}, t, x);
                recover_child({life}, t, x);""")
        if name == "round_trip":
            new = change(new, "            //@ assert n == cap;", """            //@ assert n == cap;
            //@ vec::cancel('a, currentThread, x);
            //@ recover_child('a, currentThread, x);""")
            new = frame.span(new, "            //@ open vec::delivered", "            //@ let direct =", """            //@ let k = k0;
            //@ assert full_borrow(k, vec::current(t, slot, key));
""")
            new = change(new, "ghost_cell_mutate(key, next);", "ghost_cell_mutate(key, some(next));")
            new = frame.span(new, "            //@ open_lifetime_intersection_token", "            //@ assert points_to_at_lft",
                             "            //@ recover_child('a, t, x);\n")
            new = change(new, "            //@ ghost_cell_leak::<T>(key);\n", "")
        code = change(code, old, new)
    template = (HERE / "segment_client.rs").read_text()
    at = "pub(crate) fn round_trip"
    return change(code, at, template + "\n" + at)


def variants(old):
    before, calls = handoff.variants(old)
    provider = client(before)
    head, body = provider.split("unsafe fn perform")
    boundary = "// Use the call duration"
    caller = head + "unsafe fn perform" + prepaid.erase(body.split(boundary)[0]) + boundary + calls.split(boundary)[1]
    c.require(prepaid.erase(provider) == prepaid.erase(caller), "Different Rust sources")
    c.require(closed_slot.tokens(before) == closed_slot.tokens(provider), "Changed Rust callers")
    return provider, caller


def controls(lifetime):
    for case in handoff.controls(lifetime):
        if case[0] in {
            "decrement", "read", "none", "empty", "capacity", "write", "increment", "slot", "reference",
            "other", "prefix", "tail", "zst", "maxpop", "static", "second_access", "whole_pop", "wrong_last",
            "panic_last", "short_pop", "wrong_slot", "wrong_panic", "panic_join", "wrong_duration",
            "premature", "header", "short_push", "second_ref",
        }:
            yield case
    narrow, lend, recover, trip, push = "narrow", "lend_slot", "recover_child", "round_trip", c.PUSH
    miss = "No matching heap chunks: "
    points = "points_to_<vec::Vec<T, A>>("
    loan = "full_borrow("
    end = "borrow_end(k, vec::segment(t, x, v, id, p, cap, n, spare, tag, key));"
    close = "close segment::<T, A>(t, x, v, id, p, cap, n, spare, tag, key)();"
    write = "ghost_cell_mutate(key, some(value));"
    ask = "open request(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);"
    access = "open_full_borrow(share, k, direct);"
    public = FORGET.replace("'a", "k")
    local = "recover_child('a, t, x);"
    line = "\n            //@ "
    for label, fn, proto, old, new, reason in (
        ("omit", push, False, handoff.GIVE, "assert true;",
         miss + "[frac]lifetime_token(k0)"),
        ("no_forget", push, True, public, "", miss + loan),
        ("unknown", push, True, public, public + "\n                    assert [1/2]ghost_cell::<option<T>>(key0, some(value));",
         miss + "[1/2]ghost_cell<"),
        ("wrong_time", push, True, public, public.replace("(k,", "('static,"),
         miss + "[_]lifetime_token(lft_of('static_typeid))"),
        ("no_cancel", push, True, "cancel(k, _t, self);\n                ghost_cell_leak", "ghost_cell_leak",
         miss + "[_]ghost_cell<option<T>>(key, _)"),
        ("prefix_owner", narrow, False, "foreach_append(xs, [later]);", "", miss + "foreach<T>(append(xs,"),
        ("no_append", narrow, False, "append_slot(id.lft, p, n);", "", miss + "array_at_lft<T>("),
        ("no_split", narrow, False, "split_spare(id.lft, p, n, cap);", "",
         miss + "array_at_lft_<T>("),
        ("no_join", narrow, False, "join_spare(id.lft, p, n, cap);", "",
         "produce_function_pointer_chunk body leaks heap chunks: vec::saved_tail<T>("),
        ("other_tag", narrow, False, "close exists(tag);", "assert deposit::<T>(id.lft, cap, tag + 1)();",
         "cap, (tag + 1))()"),
        ("stale_tail", narrow, False, "cap - (n + 1), tail(free)", "cap - (n + 1), free",
         "Cannot prove (n = cap ? nil : tail(free)) == free"),
        ("old_prefix", narrow, False, "array_at_lft(id.lft, p, n + 1, append(xs, [later]))",
         "array_at_lft(id.lft, p, n + 1, xs)",
         "Cannot prove append(xs, cons(later0, nil)) == xs"),
        ("no_mark", lend, False, write, "",
         "Cannot prove that 'none' is not an instance of constructor 'none'"),
        ("no_loan", lend, False, ACTIVATE, "", miss + "full_borrow(k, vec::current("),
        ("longer", lend, False, ACTIVATE, ACTIVATE.replace("(k,", "(r,"), miss + "full_borrow(r,"),
        ("second_header", lend, False, ACTIVATE, ACTIVATE + "\n    assert *x |-> _;", points),
        ("second_deposit", lend, False, ACTIVATE, ACTIVATE + "\n    assert deposit::<T>(id.lft, cap, tag)();",
         miss + "vec::deposit("),
        ("take_prefix", lend, False, ask, ask + "\n    assert array_at_lft(id.lft, p, n, _);",
         miss + "array_at_lft<T>("),
        ("take_tail", lend, False, ask, ask + "\n    assert saved_tail(id.lft, p, n, cap, _);",
         miss + "vec::saved_tail<T>("),
        ("take_end", lend, False, ask, ask + "\n    assert borrow_end_token(k, _);", miss + "borrow_end_token("),
        ("wrong_state", lend, False, close, close.replace("tag, key", "tag + 1, key"), miss + "vec::permit<T>("),
        ("duplicate", lend, False, ACTIVATE, ACTIVATE + "\n    " + ACTIVATE, miss + "full_borrow(k, sep("),
        ("forget_update", "forget", False, "ghost_cell_mutate(key, some(later));", "",
         "Cannot prove value1 == v0"),
        ("again", recover, False, end, end + "\n    " + end, miss + "borrow_end_token("),
        ("early_end", recover, False, "end_lifetime(local);", "", "lifetime_dead_token(local)"),
        ("child_header", recover, False, end, "assert *x |-> _;\n    " + end, points),
        ("wrong_key", recover, False, end, end.replace("tag, key", "tag, key + 1"), miss + "borrow_end_token("),
        ("tied", "begin_child", False, "close_lifetime_intersection_token(q, r, local);", "",
         "lifetime_token(lifetime_intersection("),
        ("lost_fraction", "begin_child", False, "close [1 - q]saved(local);",
         "leak [1 - q]lifetime_token(local);", miss + "[(1 - q)]lifetime_token(local)"),
        ("early", trip, False, access, "assert *x |-> _;" + line + access, points),
        ("before_end", trip, False, access, access + line + local,
         miss + "[share0]lifetime_token(k0)"),
        ("no_recover", trip, False, "            //@ " + local, "            //@ assert true;", "points_to_at_lft<T>("),
        ("stale", trip, False, "ghost_cell_mutate(key, some(next));", "assert true;",
         "Cannot prove value0 == replacement"),
        ("old_value", trip, False, "assert points_to_at_lft(id.lft, slot, next);",
         "assert points_to_at_lft(id.lft, slot, value);",
         "Cannot prove item == value"),
        ("cancelled", trip, False, "vec::cancel('a, currentThread, x);", "assert true;",
         miss + "[share0]lifetime_token(k0)"),
        ("lost_unwind", "perform", True, "vec::cancel('s, t, x);", "",
         miss + "[1/8]lifetime_token(k)"),
    ):
        yield label, fn, [(old, new)], proto, reason


def mutate(case):
    label, fn, edits, _, _ = case
    if fn not in ("narrow", "lend_slot", "forget", "begin_child", "recover_child", "perform"):
        return partition.mutant(case)
    tree = Path("bad_" + label)
    shutil.copytree("partition_unwind", tree)
    vec = fn in ("narrow", "lend_slot", "forget")
    path = tree / (VEC if vec else CLIENT)
    source = path.read_text()
    rule = prepaid.method(source, fn) if fn == "perform" else section(source, "lem " + fn + "<", "\n}")
    ((old, new),) = edits
    path.write_text(change(source, rule, change(rule, old, new)))
    return tree, ("vec::" if vec else "round_trip::") + fn


def negative(case):
    label, _, _, prototype, reason = case
    tree, name = mutate(case)
    scoped.reject(label, tree, name, prototype, reason)


def selected(tree, log, lifetime):
    mode = tree.split("_")[-1]
    partition.check_selection(log, mode)
    _, visit = prepaid.check_scoped(tree, log)
    caller = tree.startswith("caller_")
    for fn in ("narrow", "start", "cancel", "forget"):
        c.check_body(log, "vec::" + fn, safe=False)
    for fn in ("begin_child", "recover_child"):
        c.check_body(log, "round_trip::" + fn, safe=False)
    for fn in ("round_trip", "keep_prefix"):
        visit(fn, "begin_child('a, t, x, _q_a/2);", 2, 2)
        visit(fn, "                vec::cancel('a, t, x);", 0, 2)
        visit(fn, "                recover_child('a, t, x);", 0, 2)
    if not caller:
        visit("perform", "begin_child('s, t, x, 1/8);", 1, 1)
        visit("perform", "vec::cancel('s, t, x);", 0, 1)
        visit("perform", "recover_child('s, t, x);", 0, 1)
    for statement in (
        "vec::cancel('a, currentThread, x);", "recover_child('a, currentThread, x);",
        "assert full_borrow(k, vec::current(t, slot, key));", "open_full_borrow(share, k, direct);",
        "ghost_cell_mutate(key, some(next));", "//@ recover_child('a, t, x);",
        "assert points_to_at_lft(id.lft, slot, next);", "close vec::final_input(t, id.lft, p, n + 1, [next]);",
    ):
        visit("round_trip", statement, 1, 1)
    vec = Path(tree, VEC).read_text()
    client = Path(tree, CLIENT).read_text()
    push_fn = closed.method(vec, c.PUSH)
    c.require("loan == " + lifetime + " &*&" in push_fn, "Missing duration constraint")
    c.require("assert k == " + lifetime + ";" in push_fn, "Missing receiver constraint")
    c.require(handoff.CALL in client, "Review caller duration")
    # Only the safety proof's conversion may depend on the complete ranges.
    rules = section(vec, "pred_ctor segment<T, A>", ACTIVATE)
    contract = push_fn.split("safety_proof {")[0]
    for banned in ("saved_tail(", "array_at_lft(", "foreach(", "outer: bool", "borrow_end_token("):
        c.require(banned not in rules + contract, "Review slot scope " + banned)
    c.require(vec.count(ACTIVATE) == 1, "Expected one common conversion")

    def hits(source, file, body, statement, *counts):
        c.require(body.count(statement) == len(counts), "Review " + statement)
        for stamp, expected in zip(re.finditer(re.escape(statement), body), counts):
            line = source.count("\n", 0, source.index(body) + stamp.start()) + 1
            site = re.escape(f"{tree}/{file}({line},")
            n = len(re.findall(site + r"[\d,-]+\): Executing statement", log))
            c.require(n == expected, f"Review {tree}/{file} line {line}, got {n} visits instead of {expected}")

    for fn, items in (
        ("start", (("open segment::<T, A>", 1), ("close request(", 1))),
        ("narrow", (("open Frame();", 2), ("start(k, k,", 2),
                    ("assert *x |-> v &*& Vec(t, v, id, p, cap, n)", 2),
                    ("foreach_append(xs, [later]);", 1), ("assert *x |-> w &*& w.buf == v.buf", 1))),
        ("cancel", (("close_full_borrow_strong_();", 1),)),
        ("lend_slot", (("ghost_cell_mutate(key, some(value));", 1), ("close_full_borrow_strong_();", 1),
                       ("assert points_to_at_lft(id.lft, slot, ?later);", 1), (ACTIVATE, 1))),
        ("forget", (("ghost_cell_mutate(key, some(later));", 1),)),
    ):
        rule = section(vec, "lem " + fn + "<", "\n}")
        for statement, count in items:
            hits(vec, VEC, rule, statement, count)
    for fn, items in (
        ("begin_child", ("borrow(k, vec::segment(", "vec::start(r, k,")),
        ("recover_child", ("end_lifetime(local);", "borrow_end(k, vec::segment(", "open vec::segment::<T, A>")),
    ):
        for statement in items:
            hits(client, CLIENT, section(client, "lem " + fn + "<", "\n}"), statement, 1)
    unwind = int(mode == "unwind")
    hits(vec, VEC, push_fn, CANCEL.replace("'a", "k"), unwind, 1)
    hits(vec, VEC, push_fn, handoff.GIVE, 3)
    for statement in (NARROW.replace("'a", "k"), "assert ret == Result::Err(value)", "assert ret == Result::Ok(slot);",
                      "assert full_borrow(k, current(_t, slot, key0));", FORGET.replace("'a", "k"),
                      elided.SLOT.replace("'a", lifetime)):
        hits(vec, VEC, push_fn, statement, 1)
    old = closed.method(Path("verified", VEC).read_text(), c.POP)
    for is_unwind in (False, True):
        hits(vec, VEC, closed.method(vec, c.POP), partition.post(old, is_unwind), unwind if is_unwind else 2)
    print(f"Checked both public prototypes and bodies, nine accessors and the shared slot contract in {tree}")


def stage():
    handoff.stage_pair(variants, vector)


def verify(panic):
    return handoff.verify_pair(panic, REQUEST, selected)


if __name__ == "__main__":
    handoff.run_suite("segment", "Shared slot contract", stage, verify, controls, negative)
