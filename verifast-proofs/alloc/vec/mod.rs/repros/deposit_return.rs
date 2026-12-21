// Start at the successful push postcondition, before returning a
// reference. The lender keeps due. The borrower can replace the value
// using the standard reference contents without learning the tag.
/*@
pred_ctor saved_owner<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t,
                            p: *T, cap: usize, n: usize, xs: list<T>, spare: list<option<T>>)() =
    *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), spare);

pred due<T, A>(k: lifetime_t, r: lifetime_t, q: real, t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>,
               id: alloc_id_t, p: *T, cap: usize, n: usize, xs: list<T>, spare: list<option<T>>) =
    claim::<T>(id.lft, cap, r, q, ?tag) &*&
    borrow_end_token(k, sep(saved_owner(t, x, v, id, p, cap, n, xs, spare),
        sep(full_borrow_content_at_lft(id.lft, t, p + n), deposit::<T>(id.lft, cap, tag))));

lem issue<T, A>(k: lifetime_t, r: lifetime_t, q: real, t: thread_id_t, x: *Vec<T, A>, n: usize)
    nonghost_callers_only
    req 0 <= n &*& *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, n + 1) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), ?spare) &*&
        points_to_at_lft(id.lft, p + n, ?value) &*& <T>.own(t, value) &*&
        if needs_token::<T>(id.lft, cap) { lifetime_inclusion(r, id.lft) == true &*& [q]lifetime_token(r) } else { true };
    ens due(k, r, q, t, x, v, id, p, cap, n, xs, spare) &*& full_borrow(k, <T>.full_borrow_content(t, p + n));
{
    Vec_inv();
    let tag = reserve::<T>(id.lft, cap, r, q);
    let frame = saved_owner(t, x, v, id, p, cap, n, xs, spare);
    let cell = full_borrow_content_at_lft(id.lft, t, p + n);
    let guard = deposit::<T>(id.lft, cap, tag);
    close saved_owner::<T, A>(t, x, v, id, p, cap, n, xs, spare)();
    close full_borrow_content_at_lft::<T>(id.lft, t, p + n)();
    close sep(cell, guard)();
    close sep(frame, sep(cell, guard))();
    borrow(k, sep(frame, sep(cell, guard)));
    full_borrow_split(k, frame, sep(cell, guard));
    leak full_borrow(k, frame);
    close due(k, r, q, t, x, v, id, p, cap, n, xs, spare);
    activate_slot(k, id.lft, cap, tag, t, p + n, false, 0);
}

// No knowledge of what the borrower did is needed, just the end of k.
// Recover every part of the ordinary owner and the calling fraction.
lem collect<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req due(k, ?r, ?q, t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare) &*& [_]lifetime_dead_token(k);
    ens *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*& exists::<T>(?later) &*&
        array_at_lft(id.lft, p, n + 1, append(xs, [later])) &*& foreach(append(xs, [later]), own(t)) &*&
        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), spare) &*&
        if needs_token::<T>(id.lft, cap) { [q]lifetime_token(r) } else { true };
{
    open due(k, r, q, t, x, v, id, p, cap, n, xs, spare);
    assert claim::<T>(id.lft, cap, r, q, ?tag);
    let frame = saved_owner(t, x, v, id, p, cap, n, xs, spare);
    let cell = full_borrow_content_at_lft(id.lft, t, p + n);
    let guard = deposit::<T>(id.lft, cap, tag);
    borrow_end(k, sep(frame, sep(cell, guard)));
    open sep(frame, sep(cell, guard))();
    open sep(cell, guard)();
    redeem::<T>(id.lft, cap, r, q, tag);
    open saved_owner::<T, A>(t, x, v, id, p, cap, n, xs, spare)();
    Vec_inv();
    open full_borrow_content_at_lft::<T>(id.lft, t, p + n)();
    assert points_to_at_lft(id.lft, p + n, ?later);
    close exists(later);
    append_slot(id.lft, p, n);
    close own::<T>(t)(later);
    close foreach::<T>(nil, own(t));
    close foreach([later], own(t));
    foreach_append(xs, [later]);
}
@*/
