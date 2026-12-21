// Adapted from the VeriFast 26.10 Vec proof and the one-slot and
// tracked-borrow checks in this directory. See LICENSE-VeriFast.
/*@
// The record holds no element owner. Its two halves identify whether
// a write occurred and, after a write, which value occupies the slot.
pred_ctor segment<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t,
                         p: *T, cap: usize, n: usize, spare: list<option<T>>, tag: i32, key: i32)() =
    *x |-> ?w &*& Vec(t, w, id, p, cap, ?m) &*& w.buf == v.buf &*&
    permit::<T>(id.lft, cap, n, tag) &*& [1/2]ghost_cell::<option<T>>(key, ?entry) &*&
    match entry {
        none => w == v &*& m == n &*&
            array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare),
        some(later) => 0 <= n &*& n < cap &*& m == n + 1 &*&
            points_to_at_lft(id.lft, p + n, later) &*& <T>.own(t, later) &*&
            array_at_lft_(id.lft, p + (n + 1), 0, tail(spare))
    };

pred request<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t,
                   p: *T, cap: usize, n: usize, spare: list<option<T>>, tag: i32, k: lifetime_t, q: real, key: i32) =
    lifetime_inclusion(k, r) == true &*& ghost_cell::<option<T>>(key, none) &*&
    permit::<T>(id.lft, cap, n, tag) &*&
    close_full_borrow_token_strong_(k, segment(t, x, v, id, p, cap, n, spare, tag, key), q);

lem start<T, A>(r: lifetime_t, k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>,
                id: alloc_id_t, p: *T, cap: usize, n: usize, spare: list<option<T>>, tag: i32, key: i32)
    nonghost_callers_only
    req lifetime_inclusion(k, r) == true &*& [?q]lifetime_token(k) &*&
        full_borrow(k, segment(t, x, v, id, p, cap, n, spare, tag, key)) &*&
        [1/2]ghost_cell::<option<T>>(key, none);
    ens *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare) &*&
        request(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
{
    open_full_borrow_strong_(k, segment(t, x, v, id, p, cap, n, spare, tag, key));
    open segment::<T, A>(t, x, v, id, p, cap, n, spare, tag, key)();
    close request(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
}

// The same cancellation handles Err and the restored header on unwind.
lem cancel<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req request(r, t, x, ?v, ?id, ?p, ?cap, ?n, ?spare, ?tag, ?k, ?q, ?key) &*&
        *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, none);
{
    open request(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
    let state = segment(t, x, v, id, p, cap, n, spare, tag, key);
    close segment::<T, A>(t, x, v, id, p, cap, n, spare, tag, key)();
    produce_lem_ptr_chunk restore_full_borrow_(True, state, state)() {
        open True();
    } {
        close True();
        close_full_borrow_strong_();
        leak full_borrow(k, state);
    }
}

// One conversion for every successful call. Neither array range nor
// the right to end the caller's borrow is available to this lemma.
lem lend_slot<T, A>(t: thread_id_t, x: *Vec<T, A>, n: usize)
    nonghost_callers_only
    req request(?r, t, x, ?v, ?id, ?p, ?cap, n, ?spare, ?tag, ?k, ?q, ?key) &*&
        *x |-> ?w &*& w.buf == v.buf &*& Vec(t, w, id, p, cap, n + 1) &*& 0 <= n &*& n < cap &*&
        array_at_lft_(id.lft, p + (n + 1), 0, tail(spare)) &*&
        points_to_at_lft(id.lft, p + n, ?value) &*& <T>.own(t, value);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
        full_borrow(k, current(t, p + n, key));
{
    open request(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
    open permit::<T>(id.lft, cap, n, tag);
    let slot = p + n;
    let state = segment(t, x, v, id, p, cap, n, spare, tag, key);
    let cell = marked(id.lft, t, slot, key);
    let guard = deposit::<T>(id.lft, cap, tag);
    ghost_cell_mutate(key, some(value));
    close marked::<T>(id.lft, t, slot, key)();
    close sep(cell, guard)();
    {
        pred Rest() =
            *x |-> w &*& Vec(t, w, id, p, cap, n + 1) &*&
            array_at_lft_(id.lft, slot + 1, 0, tail(spare));
        close Rest();
        produce_lem_ptr_chunk restore_full_borrow_(Rest, sep(cell, guard), state)() {
            open Rest();
            open sep(cell, guard)();
            open marked::<T>(id.lft, t, slot, key)();
            assert points_to_at_lft(id.lft, slot, ?later);
            assert [1/2]ghost_cell::<option<T>>(key, some(later));
            close permit::<T>(id.lft, cap, n, tag);
            close segment::<T, A>(t, x, v, id, p, cap, n, spare, tag, key)();
        } {
            close_full_borrow_strong_();
        }
    }
    activate_slot(k, id.lft, cap, tag, t, slot, true, key);
}

// Keep the prefix and spare tail in the original receiver's inverse.
// No full vector permission is available through the resulting request.
lem narrow<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, Vec_full_borrow_content::<T, A>(t, x), ?q) &*&
        *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, ?free) &*& backing::<T>(id.lft, cap)();
    ens *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?first) &*&
        first == (if n == cap { free } else { [head(free)] }) &*&
        request(k, t, x, v, id, p, cap, n, first, ?tag, k, q, ?key);
{
    Vec_inv();
    split_spare(id.lft, p, n, cap);
    assert array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?first);
    assert saved_tail(id.lft, p, n, cap, ?rest);
    open backing::<T>(id.lft, cap)();
    open exists::<i32>(?tag);
    close permit::<T>(id.lft, cap, n, tag);
    let key = create_ghost_cell::<option<T>>(none);
    let state = segment(t, x, v, id, p, cap, n, first, tag, key);
    close segment::<T, A>(t, x, v, id, p, cap, n, first, tag, key)();
    {
        pred Frame() =
            array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
            saved_tail(id.lft, p, n, cap, rest) &*&
            if n == cap { deposit::<T>(id.lft, cap, tag)() } else { true };
        close Frame();
        produce_lem_ptr_chunk restore_full_borrow_(Frame, state, Vec_full_borrow_content::<T, A>(t, x))() {
            open Frame();
            open segment::<T, A>(t, x, v, id, p, cap, n, first, tag, key)();
            assert *x |-> ?w;
            assert [1/2]ghost_cell::<option<T>>(key, ?entry);
            open permit::<T>(id.lft, cap, n, tag);
            match entry {
                none => {
                    join_spare(id.lft, p, n, cap);
                    assert *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
                        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
                        array_at_lft_(id.lft, p + n, cap - n, free);
                }
                some(later) => {
                    open array_at_lft_(id.lft, p + (n + 1), 0, _);
                    open saved_tail(id.lft, p, n, cap, rest);
                    append_slot(id.lft, p, n);
                    close own::<T>(t)(later);
                    close foreach::<T>(nil, own(t));
                    close foreach([later], own(t));
                    foreach_append(xs, [later]);
                    assert *x |-> w &*& w.buf == v.buf &*& Vec(t, w, id, p, cap, n + 1) &*&
                        array_at_lft(id.lft, p, n + 1, append(xs, [later])) &*&
                        foreach(append(xs, [later]), own(t)) &*&
                        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), tail(free));
                }
            }
            ghost_cell_leak::<option<T>>(key);
            close exists(tag);
            close backing::<T>(id.lft, cap)();
            close <Vec<T, A>>.own(t, w);
            open_points_to(x);
            close_points_to(&(*x).buf);
            close Vec_full_borrow_content::<T, A>(t, x)();
        } {
            close_full_borrow_strong_();
        }
    }
    start(k, k, t, x, v, id, p, cap, n, first, tag, key);
}
@*/
