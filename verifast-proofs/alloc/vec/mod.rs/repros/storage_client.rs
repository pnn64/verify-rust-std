#![no_std]
#![feature(allocator_api, proofs)]
use core::alloc::Allocator;
use core::marker::PhantomData;
use provider::vec::Vec;
use provider::round_trip::Answer;

// A local view of the existing reference. It carries no allocator
// inclusion or lifetime token. Adapted from loans.rs (LICENSE-VeriFast).
struct Access<'a, T, A: Allocator> {
    ptr: &'a mut Vec<T, A>,
    local: PhantomData<*mut ()>,
}

/*@
pred_ctor contents<T, A>(t: thread_id_t, x: *provider::vec::Vec<T, A>)() =
    *x |-> ?v &*& provider::vec::ordinary(t, v);

pred<'a, T, A> <Access<'a, T, A>>.own(t, view) =
    full_borrow('a, contents(t, view.ptr));

lem Access_own_mono<'a0, 'a1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Access_own::<'a0, T, A>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& Access_own::<'a1, T, A>(t, Access::<'a1, T, A> { ptr: v.ptr as *_ });
{
    open Access_own::<'a0, T, A>(t, v);
    full_borrow_mono('a0, 'a1, contents(t, v.ptr));
    close Access_own::<'a1, T, A>(t, Access::<'a1, T, A> { ptr: v.ptr as *_ });
}
@*/

// The prototype supplies the loan. The body separately receives a
// function lifetime from VeriFast and must get its token back on unwind.
fn run<'a, T, A: Allocator>(view: Access<'a, T, A>, value: T, replacement: T) -> Answer<T>
/*@
req thread_token(currentThread) &*& *view.ptr |-> ?v &*& provider::vec::ordinary(currentThread, v) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *view.ptr |-> ?w &*& provider::vec::ordinary(currentThread, w) &*&
    <provider::round_trip::Answer<T>>.own(currentThread, result) &*&
    result == provider::round_trip::answer(value, replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& *view.ptr |-> ?after &*& provider::vec::ordinary(currentThread, after);
@*/
/*@
safety_proof {
    open <Access<'a, T, A>>.own(_t, view);
    let recv = contents(_t, view.ptr);
    open_full_borrow(_q_a, 'a, recv);
    open contents::<T, A>(_t, view.ptr)();
    let outcome = call();
    close contents::<T, A>(_t, view.ptr)();
    close_full_borrow(recv);
    leak full_borrow('a, recv);
}
@*/
{
    provider::round_trip::through/*@::<T, A, 'a>@*/(view.ptr, value, replacement)
}

// The unwrapped entry point has an explicit resource contract. It
// does not identify the provider's direct Vec.own with ordinary.
pub unsafe fn borrowed<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T) -> Answer<T>
/*@
req thread_token(currentThread) &*& *x |-> ?v &*& provider::vec::ordinary(currentThread, v) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& provider::vec::ordinary(currentThread, w) &*&
    <provider::round_trip::Answer<T>>.own(currentThread, result) &*&
    result == provider::round_trip::answer(value, replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& *x |-> ?after &*& provider::vec::ordinary(currentThread, after);
@*/
{
    run/*@::<T, A, 'a>@*/(Access { ptr: x, local: PhantomData }, value, replacement)
}

// The second call uses the restored vector while the first answer
// remains live. Rust drops that answer on success and on unwind.
pub unsafe fn again<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, a: T, b: T, c: T, d: T) -> Answer<T>
/*@
req thread_token(currentThread) &*& *x |-> ?v &*& provider::vec::ordinary(currentThread, v) &*&
    <T>.own(currentThread, a) &*& <T>.own(currentThread, b) &*&
    <T>.own(currentThread, c) &*& <T>.own(currentThread, d);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& provider::vec::ordinary(currentThread, w) &*&
    <provider::round_trip::Answer<T>>.own(currentThread, result) &*&
    result == provider::round_trip::answer(c, d);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& *x |-> ?after &*& provider::vec::ordinary(currentThread, after);
@*/
{
    let first = unsafe { borrowed/*@::<T, A, 'a>@*/(x, a, b) };
    //@ assert first == provider::round_trip::answer(a, b);
    unsafe { borrowed/*@::<T, A, 'a>@*/(x, c, d) }
}
