// The lender keeps both the initialized prefix and the rest of the
// spare array. Only this end permission can recover the borrowed slot.
// See LICENSE-VeriFast for the underlying borrow rules.
//@ use std::alloc::alloc_id_t;
/*@
pred child<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t,
                 p: *T, cap: usize, n: usize, spare: list<option<T>>, tag: i32, k: lifetime_t, q: real, key: i32) =
    exists::<lifetime_t>(?local) &*& k == lifetime_intersection(r, local) &*&
    0 < q &*& q < 1 &*& [1 - q]saved(local) &*&
    borrow_end_token(k, vec::segment(t, x, v, id, p, cap, n, spare, tag, key));

lem begin_child<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>, q: real)
    nonghost_callers_only
    req [q]lifetime_token(r) &*& 0 < q &*& q < 1 &*&
        *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?spare) &*&
        vec::permit::<T>(id.lft, cap, n, ?tag);
    ens *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare) &*&
        vec::request(r, t, x, v, id, p, cap, n, spare, tag, ?k, q, ?key) &*&
        child(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
{
    let key = create_ghost_cell::<option<T>>(none);
    let local = begin_lifetime();
    let k = lifetime_intersection(r, local);
    close [1 - q]saved(local);
    close_lifetime_intersection_token(q, r, local);
    close vec::segment::<T, A>(t, x, v, id, p, cap, n, spare, tag, key)();
    borrow(k, vec::segment(t, x, v, id, p, cap, n, spare, tag, key));
    close exists(local);
    close child(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
    vec::start(r, k, t, x, v, id, p, cap, n, spare, tag, key);
}

lem recover_child<T, A>(r: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req child(r, t, x, ?v, ?id, ?p, ?cap, ?n, ?spare, ?tag, ?k, ?q, ?key) &*&
        [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, ?last);
    ens [q]lifetime_token(r) &*& vec::permit::<T>(id.lft, cap, n, tag) &*&
        *x |-> ?w &*& w.buf == v.buf &*&
        match last {
            none => w == v &*& Vec(t, w, id, p, cap, n) &*&
                array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, spare),
            some(item) => Vec(t, w, id, p, cap, n + 1) &*&
                array_at_lft_(id.lft, p + (n + 1), 0, tail(spare)) &*&
                points_to_at_lft(id.lft, p + n, item) &*& <T>.own(t, item)
        };
{
    open child(r, t, x, v, id, p, cap, n, spare, tag, k, q, key);
    open exists::<lifetime_t>(?local);
    open_lifetime_intersection_token(q, r, local);
    open [1 - q]saved(local);
    end_lifetime(local);
    lifetime_intersection_symm(r, local);
    close_lifetime_intersection_dead_token(local, r);
    borrow_end(k, vec::segment(t, x, v, id, p, cap, n, spare, tag, key));
    open vec::segment::<T, A>(t, x, v, id, p, cap, n, spare, tag, key)();
    assert ghost_cell::<option<T>>(key, last);
    ghost_cell_leak::<option<T>>(key);
}
@*/
