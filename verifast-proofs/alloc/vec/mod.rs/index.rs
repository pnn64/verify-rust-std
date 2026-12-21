// This module is generated in temporary proof crates. indexed.py inserts
// the annotated type, six methods and the production Drop implementation.
use crate::alloc::{Allocator, Global};
use crate::raw_vec::RawVec;
use crate::vec::max_slice_len__VeriFast_wrapper;
use core::{intrinsics, ptr, marker::PhantomData, marker::Destruct, mem::SizedTypeProperties};
//@ use std::alloc::{alloc_id_t, Layout};
//@ use raw_vec::RawVec;
//@ use std::option::Option;
//@ use std::result::Result;

// VECTOR

impl<'r, T, A: Allocator> Vec<'r, T, A> {
// METHODS
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
// DROP

// The bridge works on owned values. It never casts a Rust pointer or
// assumes that a reference can be retyped across the two declarations.

/*@
pred ordinary<T, A>(t: thread_id_t, v: vec::Vec<T, A>) =
    vec::Vec(t, v, ?alloc_id, ?ptr, ?capacity, ?len) &*&
    array_at_lft(alloc_id.lft, ptr, len, ?elems) &*& foreach(elems, own(t)) &*&
    array_at_lft_(alloc_id.lft, ptr + len, capacity - len, _);

fix tag<'r, T, A>(v: vec::Vec<T, A>) -> Vec<'r, T, A> {
    Vec::<'r, T, A> { buf: v.buf, len: v.len }
}

lem give_index<'r, T, A>(t: thread_id_t, v: vec::Vec<T, A>)
    req ordinary(t, v) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true;
    ens Vec_own::<'r, T, A>(t, tag::<'r, T, A>(v));
{
    open ordinary(t, v);
    open vec::Vec(t, v, ?id, ?p, ?cap, ?n);
    let w = tag::<'r, T, A>(v);
    close Vec(t, w, id, p, cap, n);
    close Vec_own::<'r, T, A>(t, w);
}

lem remove_index<'r, T, A>(t: thread_id_t, v: vec::Vec<T, A>)
    req Vec_own::<'r, T, A>(t, tag::<'r, T, A>(v));
    ens ordinary(t, v);
{
    let w = tag::<'r, T, A>(v);
    open Vec_own::<'r, T, A>(t, w);
    open Vec(t, w, ?id, ?p, ?cap, ?n);
    close vec::Vec(t, v, id, p, cap, n);
    close ordinary(t, v);
}
@*/

// The function lifetime can temporarily fund a name for the allocator
// type lifetime. Neither the precondition nor ownership needs a token.
unsafe fn witness<T, A: Allocator>(v: crate::vec::Vec<T, A>) -> crate::vec::Vec<T, A>
//@ req ordinary(currentThread, v);
//@ ens ordinary(currentThread, result) &*& result == v;
//@ on_unwind_ens false;
{
    //@ let ka = lft_of_type::<A>();
    //@ let part = lifetime_token_trade(func_lft, 1/2, ka);
    {
        //@ let_lft 'r = ka;
        //@ give_index::<'r, T, A>(currentThread, v);
        //@ remove_index::<'r, T, A>(currentThread, v);
    }
    //@ lifetime_token_trade_back(part, ka);
    v
}
