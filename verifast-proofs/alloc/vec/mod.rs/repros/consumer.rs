#![no_std]
#![feature(allocator_api, proofs, raw_vec_internals)]
use core::alloc::Allocator;
use provider::indexed::Vec;
use provider::indexed_client::Answer;

// The functional contract of through is independent of its first
// lifetime. The second ghost lifetime fixes the index of the Vec.
// Rust infers a local mutable reborrow at each call.
pub fn owned<'r, T, A: Allocator>(mut x: Vec<'r, T, A>, value: T, replacement: T) -> Answer<T>
/*@
req thread_token(currentThread) &*& <provider::indexed::Vec<'r, T, A>>.own(currentThread, x) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <provider::indexed_client::Answer<T>>.own(currentThread, result) &*&
    result == provider::indexed_client::answer(value, replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    let pending = provider::indexed_client::through/*@::<T, A, 'r, 'r>@*/(&mut x, value, replacement);
    core::mem::drop(x);
    pending
}

pub struct Inputs<T, B> {
    pub buf: B,
    pub n: usize,
    pub value: T,
    pub replacement: T,
}

// Consume an initialized input record and write into separate storage.
// The caller owns both storage locations again on either exit. Only
// normal return gives ownership of their result.
pub unsafe fn scoped_use<T, A: Allocator>(args: *mut Inputs<T, provider::raw_vec::RawVec<T, A>>, dst: *mut Answer<T>)
/*@
req thread_token(currentThread) &*& *dst |-> _ &*& *args |-> ?v &*&
    provider::indexed::parts(currentThread, v.buf, v.n) &*&
    <T>.own(currentThread, v.value) &*& <T>.own(currentThread, v.replacement);
@*/
/*@
ens thread_token(currentThread) &*& *args |-> _ &*& *dst |-> ?answer &*&
    <provider::indexed_client::Answer<T>>.own(currentThread, answer) &*&
    answer == provider::indexed_client::answer(v.value, v.replacement);
@*/
//@ on_unwind_ens thread_token(currentThread) &*& *args |-> _ &*& *dst |-> _;
{
    {
        //@ let_lft 'r = func_lft;
        let out = unsafe { construct/*@::<'r, T, A>@*/(move_out(args)) };
        unsafe { core::ptr::write(dst, out) };
    }
}

unsafe fn move_out<V>(p: *mut V) -> V
//@ req *p |-> ?v;
//@ ens *p |-> _ &*& result == v;
//@ on_unwind_ens false;
{
    unsafe { core::ptr::read(p as *const V) }
}

// Keep the answer in a local until drop returns. On a panic from
// through, rustc drops x. On a panic from drop, it drops pending.
pub unsafe fn construct<'r, T, A: Allocator + 'r>(v: Inputs<T, provider::raw_vec::RawVec<T, A>>) -> Answer<T>
/*@
req thread_token(currentThread) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    provider::indexed::parts(currentThread, v.buf, v.n) &*&
    <T>.own(currentThread, v.value) &*& <T>.own(currentThread, v.replacement);
@*/
/*@
ens thread_token(currentThread) &*& <provider::indexed_client::Answer<T>>.own(currentThread, result) &*&
    result == provider::indexed_client::answer(v.value, v.replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    let Inputs { buf, n, value, replacement } = v;
    let mut x = unsafe { provider::indexed::assemble/*@::<'r, T, A>@*/(buf, n) };
    let pending = provider::indexed_client::through/*@::<T, A, 'r, 'r>@*/(&mut x, value, replacement);
    core::mem::drop(x);
    pending
}
