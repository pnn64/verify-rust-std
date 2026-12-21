// Split the additional token out of the public prototype. The ordinary
// borrow of the vector survives and can be passed to the body. The
// inverse accepts any replacement satisfying the ordinary invariant.
/*@
lem split_receiver<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req full_borrow(k, Vec_full_borrow_content::<T, A>(t, x)) &*& [?f]lifetime_token(k);
    ens full_borrow(k, slot::contents::<T, A>(t, x)) &*& [f]lifetime_token(k) &*&
        lifetime_inclusion(k, lft_of_type::<A>()) == true;
{
    let receiver = Vec_full_borrow_content::<T, A>(t, x);
    let ordinary = slot::contents::<T, A>(t, x);
    open_full_borrow_strong_(k, receiver);
    open Vec_full_borrow_content::<T, A>(t, x)();
    open <Vec<T, A>>.own(t, ?v);
    open_points_to(&(*x).buf);
    close_points_to(x);
    assert [?part]lifetime_token(lft_of_type::<A>());
    let guard = lifetime_token_(part, lft_of_type::<A>());
    close lifetime_token_(part, lft_of_type::<A>())();
    close slot::contents::<T, A>(t, x)();
    close sep(ordinary, guard)();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(ordinary, guard), receiver)() {
        open True();
        open sep(ordinary, guard)();
        open slot::contents::<T, A>(t, x)();
        open lifetime_token_(part, lft_of_type::<A>())();
        assert *x |-> ?w;
        close <Vec<T, A>>.own(t, w);
        open_points_to(x);
        close_points_to(&(*x).buf);
        close Vec_full_borrow_content::<T, A>(t, x)();
    } {
        close True();
        close_full_borrow_strong_();
    }
    split_allocator_loan::<A>(k, ordinary, part);
}
@*/

/*@
inductive push_mode = values | reference(loan: lifetime_t, access: lifetime_t, frac: real);
@*/
