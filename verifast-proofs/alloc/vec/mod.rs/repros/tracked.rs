// Additional Vec rules for the test crate. The header and array terms
// come from verified/vec/mod.rs and round_trip.rs (LICENSE-VeriFast).
/*@
// The key records either the untouched vector or the current last
// element. It does not own another copy of that element.
pred_ctor snapshot<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>,
    id: alloc_id_t, p: *T, cap: usize, n: usize, xs: list<T>, spare: list<option<T>>, key: i32)() =
    *x |-> ?w &*& Vec(t, w, id, p, cap, ?m) &*& w.buf == v.buf &*&
    array_at_lft(id.lft, p, m, ?ys) &*& foreach(ys, own(t)) &*&
    array_at_lft_(id.lft, p + m, cap - m, ?rest) &*&
    [1/2]ghost_cell::<option<T>>(key, ?entry) &*&
    match entry {
        none => w == v &*& m == n &*& ys == xs &*& rest == spare,
        some(item) => n < cap &*& m == n + 1 &*& ys == append(xs, [item]) &*& rest == tail(spare)
    };

pred_ctor tracked<T>(t: thread_id_t, storage: lifetime_t, slot: *T, key: i32)() =
    points_to_at_lft(storage, slot, ?item) &*& <T>.own(t, item) &*&
    [1/2]ghost_cell::<option<T>>(key, some(item));

pred active<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T, cap: usize,
                  n: usize, xs: list<T>, spare: list<option<T>>, k: lifetime_t, q: real, key: i32) =
    close_full_borrow_token_strong_(k, snapshot(t, x, v, id, p, cap, n, xs, spare, key), q) &*&
    ghost_cell::<option<T>>(key, none);

// The lender chooses how long to borrow. The same opening step is
// used by the public prototype and by the exact-value client.
lem start<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t,
                p: *T, cap: usize, n: usize, xs: list<T>, spare: list<option<T>>, key: i32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, snapshot(t, x, v, id, p, cap, n, xs, spare, key)) &*&
        [1/2]ghost_cell::<option<T>>(key, none);
    ens *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, spare) &*&
        active(t, x, v, id, p, cap, n, xs, spare, k, q, key);
{
    open_full_borrow_strong_(k, snapshot(t, x, v, id, p, cap, n, xs, spare, key));
    open snapshot::<T, A>(t, x, v, id, p, cap, n, xs, spare, key)();
    close active(t, x, v, id, p, cap, n, xs, spare, k, q, key);
}

// The unchanged state is also needed after the split header is
// reconstructed on an unwind from the capacity check.
lem cancel<T, A>(t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req active(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?k, ?q, ?key) &*&
        *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, spare);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, none);
{
    open active(t, x, v, id, p, cap, n, xs, spare, k, q, key);
    let whole = snapshot(t, x, v, id, p, cap, n, xs, spare, key);
    close snapshot::<T, A>(t, x, v, id, p, cap, n, xs, spare, key)();
    produce_lem_ptr_chunk restore_full_borrow_(True, whole, whole)() {
        open True();
    } {
        close True();
        close_full_borrow_strong_();
        leak full_borrow(k, whole);
    }
}

lem issue<T, A>(t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req active(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?k, ?q, ?key) &*&
        *x |-> ?w &*& w.buf == v.buf &*& Vec(t, w, id, p, cap, n + 1) &*& n < cap &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), tail(spare)) &*&
        points_to_at_lft(id.lft, p + n, ?value) &*& <T>.own(t, value);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
        full_borrow(k, tracked(t, id.lft, p + n, key));
{
    open active(t, x, v, id, p, cap, n, xs, spare, k, q, key);
    let whole = snapshot(t, x, v, id, p, cap, n, xs, spare, key);
    let slot = p + n;
    ghost_cell_mutate(key, some(value));
    close tracked::<T>(t, id.lft, slot, key)();
    {
        pred Rest() =
            *x |-> w &*& Vec(t, w, id, p, cap, n + 1) &*&
            array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
            array_at_lft_(id.lft, slot + 1, cap - (n + 1), tail(spare));
        close Rest();
        produce_lem_ptr_chunk restore_full_borrow_(Rest, tracked(t, id.lft, slot, key), whole)() {
            open Rest();
            open tracked::<T>(t, id.lft, slot, key)();
            assert points_to_at_lft(id.lft, slot, ?replacement);
            Vec_inv();
            append_slot(id.lft, p, n);
            close own::<T>(t)(replacement);
            close foreach::<T>(nil, own(t));
            close foreach([replacement], own(t));
            foreach_append(xs, [replacement]);
            close snapshot::<T, A>(t, x, v, id, p, cap, n, xs, spare, key)();
        } {
            close_full_borrow_strong_();
        }
    }
}

// Forget the value only when handing the slot to an arbitrary Rust
// caller. The inverse updates the record to whatever that caller leaves.
lem forget_value<T>(k: lifetime_t, storage: lifetime_t, t: thread_id_t, slot: *T, key: i32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, tracked(t, storage, slot, key)) &*&
        [1/2]ghost_cell::<option<T>>(key, some(?value));
    ens [q]lifetime_token(k) &*& full_borrow(k, full_borrow_content_at_lft(storage, t, slot));
{
    let cell = tracked(t, storage, slot, key);
    open_full_borrow_strong_(k, cell);
    open tracked::<T>(t, storage, slot, key)();
    assert points_to_at_lft(storage, slot, value);
    close full_borrow_content_at_lft::<T>(storage, t, slot)();
    {
        pred Log() = ghost_cell::<option<T>>(key, some(value));
        close Log();
        produce_lem_ptr_chunk restore_full_borrow_(Log, full_borrow_content_at_lft(storage, t, slot), cell)() {
            open Log();
            open full_borrow_content_at_lft::<T>(storage, t, slot)();
            assert points_to_at_lft(storage, slot, ?later);
            ghost_cell_mutate(key, some(later));
            close tracked::<T>(t, storage, slot, key)();
            ghost_cell_leak::<option<T>>(key);
        } {
            close_full_borrow_strong_();
        }
    }
}
@*/

// PUSH_PROTOTYPE
    /*@
    safety_proof {
        let t = _t;
        let parent = Vec_full_borrow_content::<T, A>(t, self);
        open_full_borrow_strong_('a, parent);
        open Vec_full_borrow_content::<T, A>(t, self)();
        open <Vec<T, A>>.own(t, ?init);
        open_points_to(&(*self).buf);
        close_points_to(self);
        assert Vec(t, init, ?aid, ?base, ?capacity, ?len);
        Vec_inv();
        assert array_at_lft(aid.lft, base, len, ?orig);
        assert array_at_lft_(aid.lft, base + len, capacity - len, ?free);
        open backing::<T>(aid.lft, capacity)();
        open exists::<lifetime_t>(?r);
        open exists::<real>(?f);
        let guard = support::<T>(aid.lft, capacity, r, f);
        let key0 = create_ghost_cell::<option<T>>(none);
        let state = snapshot(t, self, init, aid, base, capacity, len, orig, free, key0);
        close snapshot::<T, A>(t, self, init, aid, base, capacity, len, orig, free, key0)();
        close sep(state, guard)();
        produce_lem_ptr_chunk restore_full_borrow_(True, sep(state, guard), parent)() {
            open True();
            open sep(state, guard)();
            close exists(f);
            close exists(r);
            close backing::<T>(aid.lft, capacity)();
            open snapshot::<T, A>(t, self, init, aid, base, capacity, len, orig, free, key0)();
            ghost_cell_leak::<option<T>>(key0);
            assert *self |-> ?last;
            close <Vec<T, A>>.own(t, last);
            open_points_to(self);
            close_points_to(&(*self).buf);
            close Vec_full_borrow_content::<T, A>(t, self)();
        } {
            close True();
            close_full_borrow_strong_();
        }
        full_borrow_split('a, state, guard);
        start('a, t, self, init, aid, base, capacity, len, orig, free, key0);
        let outcome = call();
        match outcome {
            unwinding => {
                restore_header(self, 1, init);
                cancel(t, self);
                ghost_cell_leak::<option<T>>(key0);
                leak full_borrow('a, guard);
            }
            returning(ret) => {
                match ret {
                    Result::Err(item) => {
                        ghost_cell_leak::<option<T>>(key0);
                        leak full_borrow('a, guard);
                    }
                    Result::Ok(ptr) => {
                        forget_value('a, aid.lft, t, ptr, key0);
                        grant('a, aid.lft, capacity, r, f, t, ptr);
                        close_ref_mut_own::<'a, T>(t, ptr);
                    }
                }
                close <std::result::Result<&'a mut T, T>>.own(t, ret);
            }
        }
    }
    @*/
