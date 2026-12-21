// This module is added only in the two deferred loan harnesses. The
// driver shares the original push unwind contract and reborrow proof.
// The Send and lifetime proofs follow loans.rs (LICENSE-VeriFast).
use core::marker::PhantomData;
use crate::alloc::Allocator;
use crate::vec::Vec;
use crate::returned::Returned;
//@ use std::result::Result;
//@ use std::option::Option;
//@ use vec::{Vec, Vec_full_borrow_content};

// The only data field is the actual returned reference. Keep A invariant
// and expose the Send dependency on T to the pinned front end.
#[repr(transparent)]
struct Slot<'a, T, A> {
    ptr: &'a mut T,
    marker: PhantomData<fn(A) -> A>,
    elem: PhantomData<T>,
}

/*@
// The allocation lifetime remains attached to the permission. Access
// still requires a proof that the chosen use lies inside that lifetime.
pred delayed<T, A>(t: thread_id_t, k: lifetime_t, ptr: *T) =
    exists::<lifetime_t>(?storage) &*& lifetime_inclusion(lft_of_type::<A>(), storage) == true &*&
    full_borrow(k, full_borrow_content_at_lft(storage, t, ptr));

pred<'a, T, A> <Slot<'a, T, A>>.own(t, s) = delayed::<T, A>(t, 'a, s.ptr);

lem Slot_own_mono<'a0, 'a1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Slot_own::<'a0, T, A>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& Slot_own::<'a1, T, A>(t, Slot::<'a1, T, A> { ptr: v.ptr as *_ });
{
    open Slot_own::<'a0, T, A>(t, v);
    open delayed::<T, A>(t, 'a0, v.ptr);
    open exists(?storage);
    full_borrow_mono('a0, 'a1, full_borrow_content_at_lft(storage, t, v.ptr));
    close exists(storage);
    close delayed::<T, A>(t, 'a1, v.ptr);
    close Slot_own::<'a1, T, A>(t, Slot::<'a1, T, A> { ptr: v.ptr as *_ });
}

lem transfer_slot<T>(t0: thread_id_t, t1: thread_id_t, storage: lifetime_t, ptr: *T)
    req ghost_rec_perm_top() &*& is_Send(typeid(T)) == true &*& full_borrow_content_at_lft::<T>(storage, t0, ptr)();
    ens ghost_rec_perm_top() &*& full_borrow_content_at_lft::<T>(storage, t1, ptr)();
{
    open full_borrow_content_at_lft::<T>(storage, t0, ptr)();
    assert points_to_at_lft(storage, ptr, ?value);
    ghost_rec_perm_top_weaken(type_depth(typeid(T)));
    {
        pred before() = <T>.own(t0, value);
        pred after() = <T>.own(t1, value);
        produce_lem_ptr_chunk with_type_interp_body<T>(before, after)() {
            open before();
            Send::send(t0, t1, value);
            close after();
        } {
            close before();
            with_type_interp::<T>();
            open after();
        }
    }
    ghost_rec_perm_top_unweaken();
    close full_borrow_content_at_lft::<T>(storage, t1, ptr)();
}

lem Slot_send<'a, T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& Slot_own::<'a, T, A>(?t0, ?s);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Slot_own::<'a, T, A>(t1, s);
{
    open Slot_own::<'a, T, A>(t0, s);
    open delayed::<T, A>(t0, 'a, s.ptr);
    open exists(?storage);
    let src = full_borrow_content_at_lft(storage, t0, s.ptr);
    let dst = full_borrow_content_at_lft(storage, t1, s.ptr);
    produce_lem_ptr_chunk implies(src, dst)() {
        transfer_slot(t0, t1, storage, s.ptr);
    } {
        produce_lem_ptr_chunk implies(dst, src)() {
            transfer_slot(t1, t0, storage, s.ptr);
        } {
            full_borrow_implies('a, src, dst);
        }
    }
    close exists(storage);
    close delayed::<T, A>(t1, 'a, s.ptr);
    close Slot_own::<'a, T, A>(t1, s);
}
@*/

// Return a private handle for the entire named lifetime. Nothing in
// its ownership gives direct points-to access to the inserted value.
fn acquire<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T) -> Result<Slot<'a, T, A>, T>
/*@
req thread_token(?t) &*& t == currentThread &*&
    close_full_borrow_token_strong_('a, Vec_full_borrow_content::<T, A>(t, x), ?q) &*&
    *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*& <T>.own(t, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(s) => n < cap &*& s.ptr == p + n &*& <Slot<'a, T, A>>.own(t, s),
        Result::Err(item) => n == cap &*& item == value &*& <T>.own(t, item)
    };
@*/
/*@
on_unwind_ens close_full_borrow_token_strong_('a, Vec_full_borrow_content::<T, A>(t, x), q) &*&
    // PUSH_UNWIND
@*/
/*@
safety_proof {
    open_full_borrow_strong_('a, Vec_full_borrow_content::<T, A>(_t, x));
    open Vec_full_borrow_content::<T, A>(_t, x)();
    open <vec::Vec<T, A>>.own(_t, ?v0);
    open_points_to(&(*x).buf);
    close_points_to(x);
    let outcome = call();
    match outcome {
        unwinding => {
            vec::restore_header(x, 1, v0);
            close <vec::Vec<T, A>>.own(_t, v0);
            open_points_to(x);
            close_points_to(&(*x).buf);
            close Vec_full_borrow_content::<T, A>(_t, x)();
            vec::finish_receiver('a, _t, x);
        }
        returning(ret) => {
            close <std::result::Result<Slot<'a, T, A>, T>>.own(_t, ret);
        }
    }
}
@*/
{
    match unsafe { x.deferred_push(value) } {
        Err(item) => Err(item),
        Ok(ptr) => {
            let slot = Slot { ptr, marker: PhantomData, elem: PhantomData };
            //@ close <Slot<'a, T, A>>.own(t, slot);
            Ok(slot)
        }
    }
}

// This private witness is zero-sized. It names only the interval over
// which the caller will use the returned reference. A is invariant.
struct Permit<'k, A> {
    scope: PhantomData<&'k ()>,
    marker: PhantomData<fn(A) -> A>,
    local: PhantomData<*mut ()>,
}

/*@
pred<'k, A> <Permit<'k, A>>.own(t, permit) =
    lifetime_inclusion('k, lft_of_type::<A>()) == true;

lem Permit_own_mono<'k0, 'k1, A>()
    req type_interp::<A>() &*& Permit_own::<'k0, A>(?t, ?v) &*& lifetime_inclusion('k1, 'k0) == true;
    ens type_interp::<A>() &*& Permit_own::<'k1, A>(t, Permit::<'k1, A> {});
{
    open Permit_own::<'k0, A>(t, v);
    lifetime_inclusion_trans('k1, 'k0, lft_of_type::<A>());
    close Permit_own::<'k1, A>(t, Permit::<'k1, A> {});
}
@*/

// Return the standard Result. Convert the protected loan before the
// caller regains control, for the entire requested lifetime 'k.
fn issue<'a: 'k, 'k, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, permit: Permit<'k, A>)
    -> Result<&'k mut T, T>
// ISSUE_CONTRACT
{
    match acquire/*@::<T, A, 'a>@*/(x, value) {
        Err(original) => Err(original),
        Ok(s) => {
            //@ open <Slot<'a, T, A>>.own(t, s);
            //@ open delayed::<T, A>(t, 'a, s.ptr);
            //@ open exists(?storage);
            //@ lifetime_inclusion_trans('k, lft_of_type::<A>(), storage);
            //@ full_borrow_mono('a, 'k, full_borrow_content_at_lft(storage, t, s.ptr));
            //@ full_borrow_at_lft_to_full_borrow('k, storage, t, s.ptr);
            Ok(s.ptr)
        }
    }
}

// The caller supplies the witness using its own function lifetime.
// On a full vector the second field holds the unused replacement.
fn receive<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
// RECEIVE_CONTRACT
{
    // Keep ownership of the input and result across the ghost scope
    // without adding unreachable drops on the ghost commands. Each
    // initialized wrapper is read once and never dropped. The caller
    // still drops replacement if issue unwinds.
    let mut input = core::mem::ManuallyDrop::new(value);
    let mut output;
    let permit = Permit { scope: PhantomData, marker: PhantomData, local: PhantomData };
    {
        //@ let_lft 'k = func_lft;
        // Check the private constructor, then pass the pure fact to
        // issue's functional contract as its own safety proof does.
        //@ close <Permit<'k, A>>.own(t, permit);
        //@ open <Permit<'k, A>>.own(t, permit);
        let value = unsafe { core::ptr::read(&mut *input) };
        output = core::mem::ManuallyDrop::new(match issue/*@::<'a, 'k, T, A>@*/(x, value, permit) {
            Err(original) => {
                //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
                Returned { original, popped: Some(replacement) }
            }
            Ok(ptr) => {
                //@ let cell = <T>.full_borrow_content(t, ptr);
                //@ open_full_borrow(1/2, func_lft, cell);
                //@ open_full_borrow_content(t, ptr);
                let original = core::mem::replace(ptr, replacement);
                //@ close_full_borrow_content(t, ptr);
                //@ close_full_borrow(cell);
                //@ leak full_borrow(func_lft, cell);
                //@ close <std::option::Option<T>>.own(t, Option::None);
                Returned { original, popped: None }
            }
        });
    }
    unsafe { core::ptr::read(&mut *output) }
}

// CHILD_LEMMAS

// Use the bare Result<&mut T, T> directly. The child borrow k stays
// live after the call. Only access at the intersection is needed to
// replace the value. End the child before touching the parent again.
fn reuse<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
// REBORROW_CONTRACT
{
    match unsafe { x.deferred_push(value) } {
        Err(original) => {
            //@ end_child('a, local, receiver, q);
            //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
            Returned { original, popped: Some(replacement) }
        }
        Ok(s) => {
            //@ open delayed::<T, A>(t, k, s);
            //@ open exists(?storage);
            //@ let access = lifetime_intersection(func_lft, k);
            //@ lifetime_intersection_symm(func_lft, k);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), storage);
            //@ lifetime_inclusion_trans(access, func_lft, storage);
            //@ full_borrow_mono(k, access, full_borrow_content_at_lft(storage, t, s));
            //@ full_borrow_at_lft_to_full_borrow(access, storage, t, s);
            //@ close_lifetime_intersection_token(q, func_lft, k);
            //@ let cell = <T>.full_borrow_content(t, s);
            //@ open_full_borrow(q, access, cell);
            //@ open_full_borrow_content(t, s);
            let original = core::mem::replace(s, replacement);
            //@ close_full_borrow_content(t, s);
            //@ close_full_borrow(cell);
            //@ leak full_borrow(access, cell);
            //@ open_lifetime_intersection_token(q, func_lft, k);
            //@ end_child('a, local, receiver, q);
            //@ open_full_borrow(q, 'a, receiver);
            //@ open Vec_full_borrow_content::<T, A>(t, x)();
            //@ open <vec::Vec<T, A>>.own(t, ?v1);
            //@ open_points_to(&(*x).buf);
            //@ close_points_to(x);
            let popped = x.pop();
            //@ assert *x |-> ?v2;
            //@ close <vec::Vec<T, A>>.own(t, v2);
            //@ open_points_to(x);
            //@ close_points_to(&(*x).buf);
            //@ close Vec_full_borrow_content::<T, A>(t, x)();
            //@ close_full_borrow(receiver);
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original, popped }
        }
    }
}

// Lend the vector to receive for a child lifetime. Its call to issue
// returns a plain mutable reference. Pop only after the child has ended.
fn resume_loan<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
// RESUME_CONTRACT
{
    // Move each aggregate once across the ghost lifetime boundary.
    // receive takes both inputs and drops the replacement on unwind.
    let mut inputs = core::mem::ManuallyDrop::new(Returned { original: value, popped: replacement });
    let mut answer;
    {
        //@ let_lft 'b = k;
        let pair = unsafe { core::ptr::read(&mut *inputs) };
        answer = core::mem::ManuallyDrop::new(receive/*@::<T, A, 'b>@*/(x, pair.original, pair.popped));
    }
    //@ end_child('a, local, receiver, q);
    let response = unsafe { core::ptr::read(&mut *answer) };
    match response.popped {
        // On failure receive returns the unused replacement in Some.
        Some(_) => response,
        None => {
            // A pop unwind must be able to drop the whole response.
            //@ close <returned::Returned<T, std::option::Option<T>>>.own(t, response);
            //@ assert n < cap;
            //@ open_full_borrow(q, 'a, receiver);
            //@ open Vec_full_borrow_content::<T, A>(t, x)();
            //@ open <vec::Vec<T, A>>.own(t, ?v1);
            //@ open_points_to(&(*x).buf);
            //@ close_points_to(x);
            let popped = x.pop();
            //@ open <returned::Returned<T, std::option::Option<T>>>.own(t, response);
            //@ assert *x |-> ?v2;
            //@ close <vec::Vec<T, A>>.own(t, v2);
            //@ open_points_to(x);
            //@ close_points_to(&(*x).buf);
            //@ close Vec_full_borrow_content::<T, A>(t, x)();
            //@ close_full_borrow(receiver);
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original: response.original, popped }
        }
    }
}
