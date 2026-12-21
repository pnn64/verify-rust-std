// The same successful write supplies the public reference and the
// exact caller. The enclosing loan determines who can recover the slot.
// Based on the VeriFast Vec borrow rules (see LICENSE-VeriFast).
/*@
pred permit<T>(storage: lifetime_t, cap: usize, n: usize, tag: i32) =
    if n == cap { true } else { deposit::<T>(storage, cap, tag)() };

// A whole receiver has a restoration obligation to its original lender.
// The local caller keeps the prefix and spare tail outside the call.
pred request<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, id: alloc_id_t, p: *T, cap: usize,
                   n: usize, tag: i32, outer: bool, q: real, xs: list<T>, rest: list<option<T>>) =
    (if outer {
        close_full_borrow_token_strong_(k, Vec_full_borrow_content::<T, A>(t, x), q) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
        saved_tail(id.lft, p, n, cap, rest) &*&
        deposit::<T>(id.lft, cap, tag)()
    } else {
        permit::<T>(id.lft, cap, n, tag)
    });

pred_ctor after_write<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T,
                            cap: usize, n: usize, spare: list<option<T>>)() =
    *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*&
    array_at_lft_(id.lft, p + (n + 1), 0, spare);

// In either case access to the element uses the same predicate. No
// header, spare or storage permission is exposed with that access.
pred delivered<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T,
                     cap: usize, n: usize, spare: list<option<T>>, value: T,
                     tag: i32, outer: bool, q: real) =
    [1/2]ghost_cell::<T>(?key, value) &*&
    if outer {
        [q]lifetime_token(k) &*& full_borrow(k, current(t, p + n, key))
    } else {
        exists::<lifetime_t>(?local) &*& lifetime_token(local) &*&
        full_borrow(lifetime_intersection(k, local), current(t, p + n, key)) &*&
        borrow_end_token(lifetime_intersection(k, local),
            sep(after_write(t, x, v, id, p, cap, n, spare),
                sep(marked(id.lft, t, p + n, key), deposit::<T>(id.lft, cap, tag))))
    };

lem lend_slot<T, A>(t: thread_id_t, x: *Vec<T, A>, n: usize)
    nonghost_callers_only
    req *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, n + 1) &*& 0 <= n &*& n < cap &*&
        array_at_lft_(id.lft, p + (n + 1), 0, ?spare) &*&
        points_to_at_lft(id.lft, p + n, ?value) &*& <T>.own(t, value) &*&
        request(?k, t, x, id, p, cap, n, ?tag, ?outer, ?q, ?xs, ?rest);
    ens delivered(k, t, x, v, id, p, cap, n, spare, value, tag, outer, q);
{
    open request(k, t, x, id, p, cap, n, tag, outer, q, xs, rest);
    let slot = p + n;
    let key = create_ghost_cell(value);
    let cell = marked(id.lft, t, slot, key);
    let guard = deposit::<T>(id.lft, cap, tag);
    if outer {
        open array_at_lft_(id.lft, p + (n + 1), 0, spare);
        open saved_tail(id.lft, p, n, cap, rest);
        assert *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*&
            array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
            array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), rest) &*&
            points_to_at_lft(id.lft, p + n, value) &*& <T>.own(t, value);
        close marked::<T>(id.lft, t, slot, key)();
        close sep(cell, guard)();
        {
            pred Rest() =
                *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*&
                array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
                array_at_lft_(id.lft, slot + 1, cap - (n + 1), rest);
            close Rest();
            produce_lem_ptr_chunk restore_full_borrow_(Rest, sep(cell, guard), Vec_full_borrow_content::<T, A>(t, x))() {
                open Rest();
                open sep(cell, guard)();
                open marked::<T>(id.lft, t, slot, key)();
                assert points_to_at_lft(id.lft, slot, ?later);
                ghost_cell_leak::<T>(key);
                close exists(tag);
                close backing::<T>(id.lft, cap)();
                Vec_inv();
                append_slot(id.lft, p, n);
                close own::<T>(t)(later);
                close foreach::<T>(nil, own(t));
                close foreach([later], own(t));
                foreach_append(xs, [later]);
                close <Vec<T, A>>.own(t, v);
                open_points_to(x);
                close_points_to(&(*x).buf);
                close Vec_full_borrow_content::<T, A>(t, x)();
            } {
                close_full_borrow_strong_();
            }
        }
        activate_slot(k, id.lft, cap, tag, t, slot, true, key);
    } else {
        open permit::<T>(id.lft, cap, n, tag);
        let local = begin_lifetime();
        let short = lifetime_intersection(k, local);
        let frame = after_write(t, x, v, id, p, cap, n, spare);
        close after_write::<T, A>(t, x, v, id, p, cap, n, spare)();
        close marked::<T>(id.lft, t, slot, key)();
        close sep(cell, guard)();
        close sep(frame, sep(cell, guard))();
        borrow(short, sep(frame, sep(cell, guard)));
        full_borrow_split(short, frame, sep(cell, guard));
        leak full_borrow(short, frame);
        activate_slot(short, id.lft, cap, tag, t, slot, true, key);
        close exists(local);
    }
    close delivered(k, t, x, v, id, p, cap, n, spare, value, tag, outer, q);
}

// An arbitrary Rust caller may write any owned element, so it cannot
// keep a claim to the first value. The inverse records the later one.
lem forget<T>(k: lifetime_t, t: thread_id_t, p: *T, key: i32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, current(t, p, key)) &*&
        [1/2]ghost_cell::<T>(key, ?value);
    ens [q]lifetime_token(k) &*& full_borrow(k, <T>.full_borrow_content(t, p));
{
    let cell = current(t, p, key);
    open_full_borrow_strong_(k, cell);
    open current::<T>(t, p, key)();
    assert *p |-> value;
    close_full_borrow_content(t, p);
    {
        pred Record() = ghost_cell::<T>(key, value);
        close Record();
        produce_lem_ptr_chunk restore_full_borrow_(Record, <T>.full_borrow_content(t, p), cell)() {
            open Record();
            open_full_borrow_content(t, p);
            assert *p |-> ?later;
            ghost_cell_mutate(key, later);
            close current::<T>(t, p, key)();
            ghost_cell_leak::<T>(key);
        } {
            close_full_borrow_strong_();
        }
    }
}
@*/
