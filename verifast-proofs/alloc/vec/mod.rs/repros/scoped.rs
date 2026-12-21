#![no_std]

// obligations.sh inserts the three checked lemmas from reborrow.rs.
// A is independent of T. No relation between 'a and A is available.
pub fn scoped<'a, T, A>(p: &'a mut T) -> &'a mut T
//@ req [?q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, p));
//@ ens [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, p)) &*& result == p;
//@ on_unwind_ens false;
{
    //@ let receiver = <T>.full_borrow_content(currentThread, p);
    //@ let local = begin_lifetime();
    //@ let k = lifetime_intersection('a, local);
    //@ lifetime_token_inv('a);
    //@ if q < 1 { close [1 - q]saved(local); }
    //@ close_lifetime_intersection_token(q, 'a, local);
    //@ reborrow(k, 'a, receiver);
    //@ let ka = lft_of_type::<A>();
    //@ let part = lend_allocator(func_lft, k, ka);
    //@ assert lifetime_inclusion(k, ka) == true;
    //@ open_full_borrow(q, k, receiver);
    //@ close_full_borrow(receiver);
    //@ leak full_borrow(k, receiver);
    //@ end_child('a, local, receiver, q);
    //@ recover_allocator(func_lft, k, ka, part);
    p
}
