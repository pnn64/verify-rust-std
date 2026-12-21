#![no_std]
#![feature(allocator_api, proofs, raw_vec_internals)]
use core::alloc::Allocator;
use provider::indexed::build;
use provider::raw_vec::RawVec;
use provider::indexed_client::{self, Answer};

// FINISH

// The call contract is independent of the short reborrow lifetime.
// Its second lifetime argument identifies the vector's allocator index.
unsafe fn construct<'r, T, A: Allocator + 'r>(buf: RawVec<T, A>, len: usize, value: T, replacement: T)
    -> Answer<T>
/*@
req thread_token(currentThread) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    provider::indexed::parts(currentThread, buf, len) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <provider::indexed_client::Answer<T>>.own(currentThread, result) &*&
    result == provider::indexed_client::answer(value, replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    // SAFETY: parts supplies exactly the initialized prefix and spare storage.
    let mut x = unsafe { build/*@::<'r, T, A>@*/(buf, len) };
    let pair;
    {
        pair = crate::indexed_client::round_trip/*@::<T, A, 'r, 'r>@*/(&mut x, value, replacement);
    }
    // SAFETY: the call returns both owners before finish consumes them.
    let out = unsafe { finish(x, pair) };
    out
}

pub struct Parts<B, T> {
    pub buf: B,
    pub len: usize,
    pub value: T,
    pub replacement: T,
}

// The caller needs no chosen region, outlives hypothesis or extra token.
unsafe fn scoped_use<T, A: Allocator>(buf: RawVec<T, A>, len: usize, value: T, replacement: T)
    -> Answer<T>
/*@
req thread_token(currentThread) &*&
    provider::indexed::parts(currentThread, buf, len) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <provider::indexed_client::Answer<T>>.own(currentThread, result) &*&
    result == provider::indexed_client::answer(value, replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    // Keep a single record until the move into construct. Neither
    // input nor out needs to drop a live value when the call unwinds.
    let mut input = Some(Parts { buf, len, value, replacement });
    let mut out = None;
    //@ close <std::option::Option<provider::indexed_client::Answer<T>>>.own(currentThread, std::option::Option::None);
    {
        //@ let_lft 'r = func_lft;
        //@ close <std::option::Option<Parts<provider::raw_vec::RawVec<T, A>, T>>>.own(currentThread, std::option::Option::None);
        let p = input.take().unwrap();
        out = Some(unsafe { construct/*@::<'r, T, A>@*/(p.buf, p.len, p.value, p.replacement) });
    }
    //@ close <std::option::Option<provider::indexed_client::Answer<T>>>.own(currentThread, std::option::Option::None);
    out.take().unwrap()
}

pub struct Both<V, R> {
    pub vec: V,
    pub first: R,
    pub second: R,
}

// Require ownership after each call, then return everything to
// safe Rust. The driver also instantiates this proof for Vec<T, A>.
pub fn twice<'r, T, A: Allocator>(mut x: provider::indexed::Vec<'r, T, A>, a: T, b: T, c: T, d: T)
    -> Both<provider::indexed::Vec<'r, T, A>, Answer<T>>
/*@
req thread_token(currentThread) &*& <provider::indexed::Vec<'r, T, A>>.own(currentThread, x) &*&
    <T>.own(currentThread, a) &*& <T>.own(currentThread, b) &*&
    <T>.own(currentThread, c) &*& <T>.own(currentThread, d);
@*/
/*@
ens thread_token(currentThread) &*& <provider::indexed::Vec<'r, T, A>>.own(currentThread, result.vec) &*&
    provider::indexed::buffer(result.vec) == provider::indexed::buffer(x) &*&
    provider::indexed::length_of(result.vec) == provider::indexed::length_of(x) &*&
    <provider::indexed_client::Answer<T>>.own(currentThread, result.first) &*&
    <provider::indexed_client::Answer<T>>.own(currentThread, result.second) &*&
    result.first == provider::indexed_client::answer(a, b) &*& result.second == provider::indexed_client::answer(c, d);
@*/
//@ on_unwind_ens thread_token(currentThread);
/*@
safety_proof {
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <Both<provider::indexed::Vec<'r, T, A>, provider::indexed_client::Answer<T>>>.own(_t, pair);
        }
        unwinding => {}
    }
}
@*/
{
    let first = crate::indexed_client::round_trip/*@::<T, A, 'r, 'r>@*/(&mut x, a, b);
    let second = crate::indexed_client::round_trip/*@::<T, A, 'r, 'r>@*/(&mut x, c, d);
    Both { vec: x, first, second }
}

/*@
// Consume both returned owners. The caller can recover the four
// separate values without accessing the provider's private predicates.
lem release<'r, T, A>(t: thread_id_t,
    pair: Both<provider::indexed::Vec<'r, T, A>, provider::indexed_client::Answer<T>>, a: T, b: T, c: T, d: T)
    req <Both<provider::indexed::Vec<'r, T, A>, provider::indexed_client::Answer<T>>>.own(t, pair) &*&
        pair.first == provider::indexed_client::answer(a, b) &*& pair.second == provider::indexed_client::answer(c, d);
    ens <provider::indexed::Vec<'r, T, A>>.own(t, pair.vec) &*&
        <T>.own(t, a) &*& <T>.own(t, b) &*& <T>.own(t, c) &*& <T>.own(t, d);
{
    open <Both<provider::indexed::Vec<'r, T, A>, provider::indexed_client::Answer<T>>>.own(t, pair);
    provider::indexed_client::unpack(t, pair.first, a, b);
    provider::indexed_client::unpack(t, pair.second, c, d);
}
@*/
