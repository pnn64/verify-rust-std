// Adapted from the VeriFast 26.10 rules and the checked segment proof.
// See LICENSE-VeriFast. The lender chooses E. The write and its inverse
// can only carry E through unchanged.
/*@
pred request<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t,
                   p: *T, cap: usize, n: usize, spare: list<option<T>>, k: lifetime_t,
                   q: real, key: i32, E: pred()) =
    k == r &*& ghost_cell::<option<T>>(key, none) &*& E() &*&
    close_full_borrow_token_strong_(k, sep(segment(t, x, v, id, p, cap, n, spare, key), E), q);

lem start<T, A>(r: lifetime_t, k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>,
                id: alloc_id_t, p: *T, cap: usize, n: usize, spare: list<option<T>>, key: i32, E: pred())
    nonghost_callers_only
    req k == r &*& [?q]lifetime_token(k) &*&
        full_borrow(k, sep(segment(t, x, v, id, p, cap, n, spare, key), E)) &*&
        [1/2]ghost_cell::<option<T>>(key, none);
    ens *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare) &*&
        request(r, t, x, v, id, p, cap, n, spare, k, q, key, E);
{
    let state = segment(t, x, v, id, p, cap, n, spare, key);
    open_full_borrow_strong_(k, sep(state, E));
    open sep(state, E)();
    open segment::<T, A>(t, x, v, id, p, cap, n, spare, key)();
    close request(r, t, x, v, id, p, cap, n, spare, k, q, key, E);
}

lem cancel<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req request(r, t, x, ?v, ?id, ?p, ?cap, ?n, ?spare, ?k, ?q, ?key, ?E) &*&
        *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, none);
{
    open request(r, t, x, v, id, p, cap, n, spare, k, q, key, E);
    let state = segment(t, x, v, id, p, cap, n, spare, key);
    let before = sep(state, E);
    close segment::<T, A>(t, x, v, id, p, cap, n, spare, key)();
    close sep(state, E)();
    produce_lem_ptr_chunk restore_full_borrow_(True, before, before)() {
        open True();
    } {
        close True();
        close_full_borrow_strong_();
        leak full_borrow(k, before);
    }
}

lem lend_slot<T, A>(t: thread_id_t, x: *Vec<T, A>, n: usize)
    nonghost_callers_only
    req request(?r, t, x, ?v, ?id, ?p, ?cap, n, ?spare, ?k, ?q, ?key, ?E) &*&
        *x |-> ?w &*& w.buf == v.buf &*& Vec(t, w, id, p, cap, n + 1) &*& 0 <= n &*& n < cap &*&
        array_at_lft_(id.lft, p + (n + 1), 0, tail(spare)) &*&
        points_to_at_lft(id.lft, p + n, ?value) &*& <T>.own(t, value);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
        full_borrow(k, sep(marked(id.lft, t, p + n, key), E));
{
    open request(r, t, x, v, id, p, cap, n, spare, k, q, key, E);
    let slot = p + n;
    let state = segment(t, x, v, id, p, cap, n, spare, key);
    let cell = marked(id.lft, t, slot, key);
    ghost_cell_mutate(key, some(value));
    close marked::<T>(id.lft, t, slot, key)();
    close sep(cell, E)();
    {
        pred Rest() =
            *x |-> w &*& Vec(t, w, id, p, cap, n + 1) &*&
            array_at_lft_(id.lft, slot + 1, 0, tail(spare));
        close Rest();
        produce_lem_ptr_chunk restore_full_borrow_(Rest, sep(cell, E), sep(state, E))() {
            open Rest();
            open sep(cell, E)();
            open marked::<T>(id.lft, t, slot, key)();
            assert points_to_at_lft(id.lft, slot, ?later);
            assert [1/2]ghost_cell::<option<T>>(key, some(later));
            close segment::<T, A>(t, x, v, id, p, cap, n, spare, key)();
            close sep(state, E)();
        } {
            close_full_borrow_strong_();
        }
    }
}
@*/

// REBORROW
                // Keep the outer handle open until the reborrow ends.
                //@ assert lifetime_token(func_lft);
                //@ let cell = vec::marked(id.lft, t, slot, key);
                //@ let outer = sep(cell, True);
                //@ assert [?available]lifetime_token(k0);
                //@ lifetime_token_inv(k0);
                //@ open_full_borrow(available/2, k0, outer);
                //@ open sep(cell, True)();
                //@ open True();
                //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                //@ vec::fund::<T>(id.lft, cap, func_lft, 1/2);
                //@ assert vec::trade::<T>(id.lft, cap, func_lft, 1/2, ?fraction);
                //@ let guard = vec::support::<T>(id.lft, cap, fraction);
                // Only the shorter loan carries the typed storage fraction.
                //@ let j0 = begin_lifetime();
                //@ let j = lifetime_intersection(k0, j0);
                //@ let part = available/2;
                //@ close [1 - part]saved(j0);
                //@ close_lifetime_intersection_token(part, k0, j0);
                //@ close sep(cell, guard)();
                //@ borrow(j, sep(cell, guard));
                //@ vec::activate_slot(j, id.lft, cap, fraction, t, slot, true, key);
                //@ let direct = vec::current(t, slot, key);
                {
                    //@ let_lft 'u = j;
                    //@ assert 'u == j;
                    //@ open_full_borrow(part/2, 'u, direct);
                    //@ open vec::current::<T>(t, slot, key)();
                    //@ assert *slot |-> supplied;
                    let original = core::mem::replace/*@::<T, 'u>@*/(slot, pending.take().unwrap());
                    out = Some(original);
                }
                //@ ghost_cell_mutate(key, some(next));
                //@ close vec::current::<T>(t, slot, key)();
                //@ close_full_borrow(direct);
                //@ leak full_borrow(j, direct);
                // Recover the exact fraction before closing the original loan.
                //@ open_lifetime_intersection_token(part, k0, j0);
                //@ open [1 - part]saved(j0);
                //@ end_lifetime(j0);
                //@ lifetime_intersection_symm(k0, j0);
                //@ close_lifetime_intersection_dead_token(j0, k0);
                //@ borrow_end(j, sep(cell, guard));
                //@ open sep(cell, guard)();
                //@ vec::repay::<T>(id.lft, cap, func_lft, 1/2);
                //@ assert lifetime_token(func_lft);
                //@ close True();
                //@ close sep(cell, True)();
                //@ assert [part]lifetime_token(k0);
                //@ close_full_borrow(outer);
                //@ assert [available]lifetime_token(k0);
                //@ leak full_borrow(k0, outer);
