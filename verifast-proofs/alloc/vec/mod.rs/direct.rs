// Both safe callers use the public methods. The ordinary view and its
// type lemmas come from loans.rs. The driver also inserts the reborrow
// contract and the second proof from round_trip.rs (LICENSE-VeriFast).
use core::marker::PhantomData;
use crate::alloc::Allocator;
use crate::vec::Vec;
use crate::returned::Returned;
//@ use std::option::Option;
//@ use vec::Vec;

// VIEW

// CHILD

// Keep the input in a local Option until the first call. Its empty
// state can be dropped on either unwind path, even for a non-Copy T.
fn use_reference<'a, T, A: Allocator>(view: Loan<'a, T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
// REBORROW_CONTRACT
{
    let x = view.ptr;
    let mut input = Some(value);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    //@ let access = lifetime_intersection(func_lft, k);
    //@ lifetime_intersection_symm(func_lft, k);
    //@ lifetime_inclusion_trans(access, func_lft, lft_of_type::<A>());
    //@ vec::Vec_inv();
    //@ lifetime_inclusion_trans(access, lft_of_type::<A>(), id.lft);
    //@ close exists(vec::reference(k, access, q));
    match x.push_within_capacity(input.take().unwrap()) {
        Err(original) => {
            //@ end_child('a, local, receiver, q);
            //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
            Returned { original, popped: Some(replacement) }
        }
        Ok(slot) => {
            //@ close_lifetime_intersection_token(q, func_lft, k);
            //@ let cell = <T>.full_borrow_content(t, slot);
            //@ open_full_borrow(q, access, cell);
            //@ open_full_borrow_content(t, slot);
            let original = core::mem::replace(slot, replacement);
            //@ close_full_borrow_content(t, slot);
            //@ close_full_borrow(cell);
            //@ leak full_borrow(access, cell);
            //@ open_lifetime_intersection_token(q, func_lft, k);
            //@ end_child('a, local, receiver, q);
            //@ open_full_borrow(q, 'a, receiver);
            //@ open contents::<T, A>(t, x)();
            let popped = x.pop();
            //@ assert *x |-> ?v2;
            //@ close contents::<T, A>(t, x)();
            //@ close_full_borrow(receiver);
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original, popped }
        }
    }
}

// VALUE_CLIENT
