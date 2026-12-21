"""Issue the paid slot loan inside push, with no second conversion by the exact caller."""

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
from repros import closed, closed_slot, deposit, elided, frame, partition, prepaid, scoped_entry as scoped

HERE = Path(__file__).resolve().parent
VEC, RAW = c.MODULES
CLIENT, HEADER = prepaid.CLIENT, prepaid.HEADER
PUBLIC = "request('a, _t, self, id, p, cap, n, tag, true, frac, xs, free)"
GIVE = "lend_slot(currentThread, self, n);"
FORGET = "forget('a, _t, slot, key);"
DELIVERY = "delivered('a, _t, self, ?inserted, id, p, cap, n, _, value, tag, true, frac)"
CALL = "x.push_within_capacity/*@::<T, A, 'a>@*/(value)"
RECEIVE = "vec::delivered('a, t, x, ?inserted, id, p, cap, n, tail(spare), value, tag, false, 1)"


def push(old):
    before = "request(?loan, currentThread, self, id, p, cap, n, ?tag, ?outer, ?q0, ?orig, ?free)"
    after = before.replace("?", "")
    new = change(old, "        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?spare)",
                 "        " + before + " &*&\n        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?spare)")
    new = frame.span(new, "    ens 0 <= n", "    @*/", """    ens 0 <= n &*& thread_token(currentThread) &*&
        if n == cap {
            """ + after + """ &*&
            *self |-> v &*& Vec(currentThread, v, id, p, cap, n) &*&
            array_at_lft_(id.lft, p + n, 0, spare) &*&
            result == Result::Err(value) &*& <T>.own(currentThread, value)
        } else {
            n < cap &*& result == Result::Ok(p + n) &*&
            delivered(loan, currentThread, self, ?w, id, p, cap, n, tail(spare), value, tag, outer, q0) &*&
            w.buf == v.buf &*& w.len == n + 1
        };
""")
    new = change(new, "    on_unwind_ens\n", "    on_unwind_ens\n        " + after + " &*&\n")
    new = change(new, "        let outcome = call();", """        open backing::<T>(id.lft, cap)();
        open exists::<i32>(?tag);
        assert saved_tail(id.lft, p, n, cap, ?free);
        assert close_full_borrow_token_strong_('a, Vec_full_borrow_content::<T, A>(_t, self), ?frac);
        close """ + PUBLIC + """;
        let outcome = call();""")
    unpack = "open " + PUBLIC + """;
                close exists(tag);
                close backing::<T>(id.lft, cap)();
                join_spare(id.lft, p, n, cap);"""
    new = change(new, "            unwinding => {\n                join_spare(id.lft, p, n, cap);",
                 "            unwinding => {\n                " + unpack)
    normal = partition.post(closed.method(Path("verified", VEC).read_text(), c.PUSH))
    new = frame.span(new, "            returning(ret) => {", "                close <std::result::Result", """            returning(ret) => {
                if n == cap {
                    """ + unpack.replace("\n", "\n    ") + """
                    """ + normal.replace("\n", "\n    ") + """
                    close <Vec<T, A>>.own(_t, v0);
                    open_points_to(self);
                    close_points_to(&(*self).buf);
                    close Vec_full_borrow_content::<T, A>(_t, self)();
                    finish_receiver('a, _t, self);
                } else {
                    let slot = p + n;
                    open """ + DELIVERY + """;
                    assert [1/2]ghost_cell::<T>(?key, value);
                    assert inserted.buf == v0.buf && inserted.len == n + 1;
                    assert ret == Result::Ok(slot);
                    """ + FORGET + """
                    close_ref_mut_own::<'a, T>(_t, slot);
                }
""")
    return change(new, "        // SAFETY: We just wrote", "        //@ " + GIVE + "\n        // SAFETY: We just wrote")


def vector(code):
    rules = (HERE / "handoff.rs").read_text().split("/*@\n")[1].removesuffix("@*/\n")
    code = frame.span(code, "// This is the successful push proof", "lem Vec_send<T, A>", rules + "\n")
    old = closed.method(code, c.PUSH)
    new = push(old)
    c.require(GHOST.sub("", old).split() == GHOST.sub("", new).split(), "Changed executable push")
    return change(code, old, new)


def client(code):
    # Each wrapper returns the same request on both exits. Only the
    # adapter reserves storage, and only the adapter can redeem it.
    for name in ("round_trip", "keep_prefix", "perform"):
        old = prepaid.method(code, name)
        inside = name == "perform"
        life, x, base = ("'s", "(p as *Vec<T, A>)", "base") if inside else ("'a", "x", "p")
        req = f"vec::request({life}, currentThread, {x}, id, {base}, cap, n, tag, false, 1, nil, nil)"
        new = old
        for tag in ("?tag", "tag"):
            perm = f"permit::<T>(id.lft, cap, n, {tag})"
            c.require(new.count(perm) == (1 if tag == "?tag" else 2 + 2 * (name == "round_trip")), name + perm)
            new = new.replace(perm, req.replace("tag", tag))
        booked = f"vec::request({life}, t, x, aid0, p0, cap0, n0, tag, false, 1, nil, nil)"
        start = prepaid.ACQUIRE if inside else "close permit::<T>(aid0.lft, cap0, n0, tag);"
        stop = prepaid.RELEASE if inside else "open permit::<T>(aid0.lft, cap0, n0, tag);"
        new = change(new, start, start + "\n    close " + booked + ";")
        new = change(new, stop, "open " + booked + ";\n    " + stop)
        if name == "round_trip":
            new = frame.span(new, "            //@ vec::Vec_inv();", "            //@ let direct =", """            //@ assert n < cap && slot == p + n;
            //@ open """ + RECEIVE + """;
            //@ open exists::<lifetime_t>(?local);
            //@ assert [1/2]ghost_cell::<T>(?key, value);
            //@ let k = lifetime_intersection('a, local);
            //@ close_lifetime_intersection_token(share, 'a, local);
            //@ let guard = vec::deposit::<T>(id.lft, cap, tag);
            //@ let frame = vec::after_write(t, x, inserted, id, p, cap, n, tail(spare));
            //@ let cell = vec::marked(id.lft, t, slot, key);
""")
            new = change(new, "open saved_vec::<T, A>", "open vec::after_write::<T, A>")
            new = change(new, "close " + req + ";", """close permit::<T>(id.lft, cap, n, tag);
            //@ close """ + req + ";")
            for banned in ("activate_slot", "//@ borrow(", "begin_lifetime(", "create_ghost_cell"):
                c.require(banned not in new, "Local conversion " + banned)
        code = change(code, old, new)
    code = frame.span(code, "/*@\npred_ctor saved_vec", "pub(crate) fn round_trip", "")
    return change(code, "x.push_within_capacity(value)", CALL)


def variants(old):
    # The independent update caller is checked in deposit.sh. Use just
    # the exact exchange here, with the same executable Rust as prepaid.
    base = old.split("// Leave the replacement")[0].rstrip() + "\n"
    provider, caller = prepaid.variants(base)
    new = client(provider)
    end = "unsafe fn perform"
    boundary = "// Use the call duration"
    head, implementation = new.split(end)
    other = head + end + prepaid.erase(implementation.split(boundary)[0]) + boundary + caller.split(boundary)[1]
    c.require(closed_slot.tokens(provider) == closed_slot.tokens(new), "Changed Rust callers")
    c.require(prepaid.erase(new) == prepaid.erase(other), "Different Rust sources")
    def qualify(proof):
        proof = frame.span(proof, "pred permit<", "pred retained<", "")
        return proof.replace("permit::<T>", "vec::permit::<T>")

    return qualify(new), qualify(other)


def stage():
    stage_pair(variants, vector)


def stage_pair(make_variants, make_vector):
    deposit.build()
    root = Path("partition")
    provider, caller = make_variants((root / CLIENT).read_text())
    path = root / VEC
    path.write_text(make_vector(path.read_text()))
    shutil.copytree(root, "caller")
    shutil.copyfile(scoped.HERE / HEADER, HEADER)
    for tree, src in (("partition", provider), ("caller", caller)):
        Path(tree, CLIENT).write_text(src)
        c.audit_assumptions(tree)


def bind(tree, panic, extra, request):
    path = Path(tree, VEC)
    source = path.read_text()
    lifetime = elided.discover(tree, source, panic, extra=extra)
    elided.install(tree, source, lifetime)
    # The diagnostic input can use the unknown region as a value.
    # Actual verification must tie the contract to the elided region.
    before = request + " &*&"
    path.write_text(change(path.read_text(), before, before + "\n        loan == " + lifetime + " &*&"))
    c.audit_assumptions(tree)
    return lifetime


def controls(lifetime):
    for case in prepaid.inherited(lifetime):
        if case[0] == "whole_push":
            yield (*case[:-1], "No matching heap chunks: vec::saved_tail<T>(")
        elif case[0] not in ("short_push", "stale_tail"):
            yield case
    public = "activate_slot(k, id.lft, cap, tag, t, slot, true, key);"
    local = public.replace("(k,", "(short,")
    access = "open_full_borrow(share, k, direct);"
    recover = "borrow_end(k, sep(frame, sep(cell, guard)));"
    record = "ghost_cell_mutate(key, later);"
    forget = FORGET.replace("'a", "k")
    push = c.PUSH
    trip = "round_trip"
    lend = "lend_slot"
    line = "\n            //@ "
    missing = "No matching heap chunks: "
    for label, fn, proto, old, new, reason in (
        ("wrong_duration", trip, False, CALL, CALL.replace("'a", "'static"),
         "Cannot prove lft_of('a_typeid) = lft_of('static_typeid)"),
        ("wrong_loan", trip, False, RECEIVE, RECEIVE.replace("'a", "'static"), "vec::delivered<T, A>("),
        ("premature", trip, False, access, "assert *slot |-> _;" + line + access, "points_to_<T>("),
        ("retag", trip, False, RECEIVE, RECEIVE.replace("tag,", "tag + 1,"), "vec::delivered<T, A>("),
        ("unpaid", trip, False, recover,
         "assert vec::deposit::<T>(id.lft, cap, tag)();" + line + recover, missing + "vec::deposit("),
        ("again", trip, False, recover, recover + line + recover, missing + "borrow_end_token("),
        ("tied", trip, False, "close_lifetime_intersection_token(share, 'a, local);", "assert true;",
         missing + "[share0]lifetime_token(lifetime_intersection("),
        ("omit", push, False, GIVE, "assert true;", missing + "vec::delivered<T, A>("),
        ("header", push, False, GIVE, GIVE + "\n        //@ assert *self |-> _;", "points_to_<vec::Vec<T, A>>("),
        ("no_forget", push, True, forget, "", missing + "full_borrow("),
        ("unknown", push, True, forget, forget + "\n                    assert [1/2]ghost_cell::<T>(key, value);",
         missing + "[1/2]ghost_cell<T>("),
        ("inserted", push, True, "inserted.len == n + 1", "inserted.len == n", "get_vec::Vec_len(w) = len0."),
        ("short_push", push, True, "assert ret == Result::Ok(slot);",
         "assert n + 1 < usize::MAX;\n                    assert ret == Result::Ok(slot);",
         "Cannot prove (len0 + 1) < 18446744073709551615."),
        ("prefix_owner", lend, False, "foreach_append(xs, [later]);", "", missing + "foreach<T>(append(xs,"),
        ("no_append", lend, False, "append_slot(id.lft, p, n);", "", missing + "array_at_lft<T>("),
        ("other_tag", lend, False, "close exists(tag);", "assert deposit::<T>(id.lft, cap, tag + 1)();",
         "cap, (tag + 1))()"),
        ("stale_tail", lend, False, "cap - (n + 1), rest) &*&", "cap - (n + 1), nil) &*&", "Cannot prove rest == nil"),
        ("public", lend, False, public, "", missing + "full_borrow(k, vec::current("),
        ("local", lend, False, local, "", missing + "full_borrow(lifetime_intersection("),
        ("duplicate", lend, False, local, local + "\n        assert *x |-> _;", "points_to_<vec::Vec<T, A>>("),
        ("debt", lend, False, local, local + "\n        assert deposit::<T>(id.lft, cap, tag)();", missing + "vec::deposit("),
        ("no_split", lend, False, "full_borrow_split(short, frame, sep(cell, guard));", "",
         "full_borrow(lifetime_intersection("),
        ("wrong_origin", lend, False, local, local.replace("short,", "k,"), missing + "full_borrow(k, sep("),
        ("forget_update", "forget", False, record, "", "Cannot prove value == v0"),
        ("second_ref", "forget", False, "assert *p |-> value;", "assert *p |-> value &*& *p |-> value;",
         missing + "points_to<T>("),
    ):
        yield label, fn, [(old, new)], proto, reason


def mutate(case):
    label, fn, edits, _, _ = case
    if fn not in ("lend_slot", "forget"):
        return partition.mutant(case)
    tree = Path("bad_" + label)
    shutil.copytree("partition_unwind", tree)
    path = tree / VEC
    source = path.read_text()
    rule = section(source, "lem " + fn + "<", "\n}")
    ((old, new),) = edits
    path.write_text(change(source, rule, change(rule, old, new)))
    return tree, "vec::" + fn


def negative(case):
    label, _, _, prototype, reason = case
    tree, name = mutate(case)
    scoped.reject(label, tree, name, prototype, reason)


def selected(tree, log, lifetime):
    panic = tree.split("_")[-1]
    partition.check_selection(log, panic)
    c.check_body(log, "vec::forget", safe=False)
    _, visit = prepaid.check_scoped(tree, log)
    for name in ("round_trip", "keep_prefix"):
        visit(name, "close vec::request('a, t, x,", 2, 2)
        visit(name, "open vec::request('a, t, x,", 2, 5)
    if tree.startswith("partition_"):
        visit("perform", "close vec::request('s, t, x,", 1, 1)
        visit("perform", "open vec::request('s, t, x,", 1, 3)
    for statement in (
        "open " + RECEIVE, "open exists::<lifetime_t>(?local);", "open_full_borrow(share, k, direct);",
        "ghost_cell_mutate(key, next);", "end_lifetime(local);", "borrow_end(k, sep(frame, sep(cell, guard)));",
        "close vec::request('a, currentThread, x,", "assert points_to_at_lft(id.lft, slot, next);",
        "close vec::final_input(t, id.lft, p, n + 1, [next]);",
    ):
        visit("round_trip", statement, 1, 1)
    source = Path(tree, VEC).read_text()
    push_fn = closed.method(source, c.PUSH)
    c.require("loan == " + lifetime + " &*&" in push_fn, "Missing duration constraint")
    c.require("assert k == " + lifetime + ";" in push_fn, "Missing receiver constraint")
    c.require(CALL in Path(tree, CLIENT).read_text(), "Review caller duration")

    def hits(body, statement, count=1):
        c.require(body.count(statement) == 1, "Review statement " + statement)
        line = source.count("\n", 0, source.index(body) + body.index(statement)) + 1
        site = re.escape(f"{tree}/{VEC}({line},")
        n = len(re.findall(site + r"[\d,-]+\): Executing statement", log))
        c.require(n == count, f"Review {tree}/{VEC} line {line}, got {n} visits instead of {count}")

    # The complete pre-loan assertion is checked at the actual transfer.
    # After it, only the slot and the proof of its initial value are live.
    lend = section(source, "lem lend_slot<T, A>", "\n}")
    for stamp in (
        "assert *x |-> v &*& Vec(t, v, id, p, cap, n + 1)",
        "assert points_to_at_lft(id.lft, slot, ?later);",
        "foreach_append(xs, [later]);", "close_full_borrow_strong_();",
        "activate_slot(k,", "activate_slot(short,", "let local = begin_lifetime();",
        "borrow(short, sep(frame, sep(cell, guard)));",
    ):
        hits(lend, stamp)
    hits(lend, "close delivered(", 2)
    hits(section(source, "lem forget<T>", "\n}"), "ghost_cell_mutate(key, later);")
    hits(push_fn, GIVE, 3)
    for statement in ("open delivered(k,", "assert ret == Result::Ok(slot);",
                      "assert inserted.buf == v0.buf && inserted.len == n + 1;",
                      FORGET.replace("'a", "k"), elided.SLOT.replace("'a", lifetime)):
        hits(push_fn, statement)
    for name in (c.POP, c.PUSH):
        old = closed.method(Path("verified", VEC).read_text(), name)
        body = closed.method(source, name)
        hits(body, partition.post(old, True), int(panic == "unwind"))
        normal = partition.post(old)
        if name == c.PUSH:
            normal = normal.replace("\n", "\n    ")
        hits(body, normal, 2 if name == c.POP else 1)
    print(f"Checked both public prototypes and bodies, nine accessors and the returned loan in {tree}")


def verify(panic):
    request = "request(?loan, currentThread, self, id, p, cap, n, ?tag, ?outer, ?q0, ?orig, ?free)"
    return verify_pair(panic, request, selected)


def verify_pair(panic, request, check_pair):
    def run(base, outcomes):
        tree = base + "_" + panic
        shutil.copytree(base, tree)
        if panic == "abort":
            c.abort_outcomes(tree, (VEC, 4), (RAW, 3), (CLIENT, outcomes))
        else:
            c.import_constant(tree)
        c.require(Path(HEADER).read_bytes() == (scoped.HERE / HEADER).read_bytes(), "Different perform contract")
        extra = scoped.interface()
        lifetime = bind(tree, panic, extra, request)
        flags = c.ABORT if panic == "abort" else c.UNWIND
        log = c.run("VeriFast " + tree, [*frame.VF, *flags, *extra, "-verbose", "1", tree + "/lib.rs"])
        check_pair(tree, log, lifetime)
        print(log.strip().splitlines()[-1])
        return lifetime

    lifetime = run("partition", 3)
    c.require(run("caller", 4) == lifetime, "Different elided push lifetime")
    for path in (VEC, RAW, CLIENT):
        a, b = [Path(base + "_" + panic, path).read_text() for base in ("partition", "caller")]
        c.require((prepaid.erase(a) == prepaid.erase(b)) if path == CLIENT else (a == b), "Changed " + path)
    return lifetime


def caller_controls():
    # Keep the existing interface, entry, parent loan and cleanup tests.
    for case in scoped.controls():
        if case[1] != "perform" or case[0] in ("pop_unwind", "push_unwind"):
            yield case


def main():
    run_suite("handoff", "Direct slot delivery", stage, verify, controls, negative)


def run_suite(prefix, title, prepare, check, cases, reject):
    sys.stdout.reconfigure(line_buffering=True)
    start = time.monotonic()
    workers = int(os.environ.get("VF_VEC_JOBS", "2"))
    c.require(workers > 0, "VF_VEC_JOBS must be positive")
    os.environ["PATH"] = str(closed.BIN) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory(prefix=f"vf-{prefix}-") as work:
        os.chdir(work)
        prepare()
        print(f"Checking {title.lower()} on the original push signature without -allow_assume.")
        with ThreadPoolExecutor(workers) as pool:
            abort = pool.submit(check, "abort")
            unwind = pool.submit(check, "unwind")
            abort.result()
            lifetime = unwind.result()
            targets = list(cases(lifetime))
            extra = list(caller_controls())
            labels = [case[0] for case in targets + extra]
            c.require(len(labels) == len(set(labels)), "Duplicate control")
            first = pool.submit(partition.compare, "abort", check_extra=prepaid.compare_scoped)
            jobs = [pool.submit(partition.compare, "unwind", check_extra=prepaid.compare_scoped)]
            jobs.extend(pool.submit(reject, case) for case in targets)
            jobs.extend(pool.submit(scoped.negative, case) for case in extra)
            first.result()
            jobs.append(pool.submit(partition.bad_refinement))
            for job in jobs:
                job.result()
        os.chdir(c.HERE)
    print(
        f"{title} passed, {len(labels)} VeriFast controls and one negative refinement "
        f"in {time.monotonic()-start:.1f}s, maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB"
    )


if __name__ == "__main__":
    main()
