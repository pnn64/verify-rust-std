/*@
// This conversion uses neither an allocator token nor an allocator bound.
// It works for a closed borrow at an arbitrary lifetime, even without
// a token for the lifetime itself.
lem ordinary_receiver<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    req full_borrow(k, Vec_full_borrow_content::<T, A>(t, x));
    ens full_borrow(k, slot::contents::<T, A>(t, x));
{
    let receiver = Vec_full_borrow_content::<T, A>(t, x);
    let ordinary = slot::contents::<T, A>(t, x);
    produce_lem_ptr_chunk implies(receiver, ordinary)() {
        open Vec_full_borrow_content::<T, A>(t, x)();
        open <Vec<T, A>>.own(t, ?v);
        open_points_to(&(*x).buf);
        close_points_to(x);
        close slot::contents::<T, A>(t, x)();
    } {
        produce_lem_ptr_chunk implies(ordinary, receiver)() {
            open slot::contents::<T, A>(t, x)();
            assert *x |-> ?w;
            close <Vec<T, A>>.own(t, w);
            open_points_to(x);
            close_points_to(&(*x).buf);
            close Vec_full_borrow_content::<T, A>(t, x)();
        } {
            full_borrow_implies(k, receiver, ordinary);
        }
    }
}
@*/
/*@
// Both caller and public prototype give the split header back to
// these same rules. No initialized or spare array escapes recovery.
lem unwind_push<T, A>(t: thread_id_t, x: *Vec<T, A>, loan: lifetime_t, frac: real)
    nonghost_callers_only
    req PUSH_FAILURE
    ens [frac]lifetime_token(loan);
{
    restore_header(x, 1, v);
    close slot::contents::<T, A>(t, x)();
    close_receiver(loan, t, x);
}

lem unwind_pop<T, A>(t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req POP_FAILURE
    ens slot::contents::<T, A>(t, x)();
{
    restore_header(header, 1/2, shorter);
    end_ref_readonly(header);
    assert *x |-> ?w;
    Vec_inv();
    retire_last(t, id.lft, p, n, cap);
    open Vec(t, v, id, p, cap, n);
    close Vec(t, w, id, p, cap, n - 1);
    close slot::contents::<T, A>(t, x)();
}
@*/
/*@
// A successful insertion hides the buffer lifetime and the vector.
// This predicate carries the loan of the element with its allocator
// evidence. It does not expose the header or the rest of the buffer.
pred held<T, A>(k: lifetime_t, t: thread_id_t, p: *T) =
    exists::<lifetime_t>(?storage) &*& lifetime_inclusion(lft_of_type::<A>(), storage) == true &*&
    full_borrow(k, full_borrow_content_at_lft(storage, t, p));

// Keep the allocation lifetime hidden in the ordinary client.
lem grant<T, A>(k: lifetime_t, access: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req held::<T, A>(k, t, p) &*& lifetime_inclusion(access, k) == true &*&
        (std::mem::size_of::<T>() == 0 || lifetime_inclusion(access, lft_of_type::<A>())) == true;
    ens full_borrow(access, <T>.full_borrow_content(t, p));
{
    open held::<T, A>(k, t, p);
    open exists(?storage);
    full_borrow_mono(k, access, full_borrow_content_at_lft(storage, t, p));
    if std::mem::size_of::<T>() == 0 {
        lend_zst(access, storage, t, p);
    } else {
        lifetime_inclusion_trans(access, lft_of_type::<A>(), storage);
        full_borrow_at_lft_to_full_borrow(access, storage, t, p);
    }
}
@*/
