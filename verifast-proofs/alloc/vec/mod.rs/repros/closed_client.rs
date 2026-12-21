// Safe direct client on the same Rust body as round_trip.rs. The driver
// inserts the ordinary contents predicate, child lifetime rules and the
// two possible cleanup states from the existing proofs (LICENSE-VeriFast).
use crate::alloc::Allocator;
use crate::vec::Vec;
use crate::returned::Returned;
//@ use std::option::Option;
//@ use vec::Vec;

/*@
CONTENTS

CHILD

// Push leaves the child active on unwind. Pop unwinds after the
// child has ended, with the original receiver opened for the call.
lem recover<T, A>(t: thread_id_t, x: *Vec<T, A>, parent: lifetime_t, local: lifetime_t, k: lifetime_t, q: real)
    nonghost_callers_only
    req k == lifetime_intersection(parent, local) &*&
        FAILURE
    ens [q]lifetime_token(parent) &*& full_borrow(parent, contents::<T, A>(t, x));
{
    let receiver = contents::<T, A>(t, x);
    if h == 1 {
        vec::unwind_push(t, x, k, q);
        end_child(parent, local, receiver, q);
    } else {
        vec::unwind_pop(t, x);
        close_full_borrow(receiver);
    }
}
@*/

fn use_plain<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(?t) &*& t == currentThread &*&
    exists::<lifetime_t>(?local) &*& exists::<real>(?q) &*& 0 < q &*& q <= 1 &*&
    end_reborrow_token(?k, 'a, ?receiver) &*& k == lifetime_intersection('a, local) &*&
    receiver == contents::<T, A>(t, x) &*&
    [q]lifetime_token(k) &*& full_borrow(k, receiver) &*&
    (if q < 1 { [1 - q]saved(local) } else { true }) &*&
    <T>.own(t, value) &*& <T>.own(t, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    full_borrow('a, contents::<T, A>(currentThread, x)) &*&
    <T>.own(currentThread, result.original) &*& <std::option::Option<T>>.own(currentThread, result.popped);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    UNWIND
@*/
/*@
safety_proof {
    vec::RECEIVER::<T, A>('a, _t, x);
    let receiver = contents::<T, A>(_t, x);
    let q = _q_a;
    let local = begin_lifetime();
    let k = lifetime_intersection('a, local);
    lifetime_token_inv('a);
    close exists(local);
    close exists(q);
    if q < 1 { close [1 - q]saved(local); }
    close_lifetime_intersection_token(q, 'a, local);
    reborrow(k, 'a, receiver);
    let outcome = call();
    match outcome {
        returning(r) => {
            close <returned::Returned<T, std::option::Option<T>>>.own(_t, r);
        }
        unwinding => { recover(_t, x, 'a, local, k, q); }
    }
    leak full_borrow('a, receiver);
}
@*/
{
    match x.push_within_capacity(value) {
        Err(original) => {
            //@ end_child('a, local, receiver, q);
            //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
            Returned { original, popped: Some(replacement) }
        }
        Ok(slot) => {
            // Access lasts only for the overlap of the call and the child.
            //@ let access = lifetime_intersection(func_lft, k);
            //@ lifetime_intersection_symm(func_lft, k);
            //@ lifetime_inclusion_trans(access, func_lft, lft_of_type::<A>());
            //@ vec::grant::<T, A>(k, access, t, slot);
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
            let popped = x.pop();
            //@ close_full_borrow(receiver);
            Returned { original, popped }
        }
    }
}
