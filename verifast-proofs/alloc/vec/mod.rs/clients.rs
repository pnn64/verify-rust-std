use crate::alloc::Allocator;
use crate::vec::Vec;
//@ use std::option::Option;
//@ use vec::Vec;

// This type-checks without a where clause. Rust infers A: 'a from the receiver.
fn implied_bound<'a, T, A: Allocator>(_: &'a mut Vec<T, A>) {
    fn needs_bound<'b, B: 'b>() {}
    needs_bound::<'a, A>();
}

unsafe fn pop_client<T, A: Allocator>(x: &mut Vec<T, A>) -> Option<T>
/*@
req *x |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _);
@*/
/*@
ens *x |-> ?w &*& <vec::Vec<T, A>>.own(currentThread, w) &*&
    <std::option::Option<T>>.own(currentThread, result) &*&
    if n == 0 { w == v &*& result == Option::None }
    else { result == Option::Some(nth(n - 1, xs)) };
@*/
//@ on_unwind_ens false;
{
    let ret = x.pop();
    //@ assert *x |-> ?w;
    //@ close <vec::Vec<T, A>>.own(currentThread, w);
    //@ close <std::option::Option<T>>.own(currentThread, ret);
    ret
}

// Construct the invariant from a zero-capacity header and zero bytes.
// This includes the usize::MAX logical spare slots of an arbitrary ZST.
unsafe fn empty_storage<T, A: Allocator>(x: &mut Vec<T, A>, value: T, replacement: T)
    -> (Option<T>, (T, Option<T>))
/*@
req thread_token(currentThread) &*& *x |-> ?v &*& v.len == 0 &*& v.buf.inner.cap.as_inner() == 0 &*&
    std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id) &*&
    pointer_within_limits(v.buf.inner.ptr.as_ptr()) == true &*&
    v.buf.inner.ptr.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.buf == v.buf &*& w.len == 0 &*& <vec::Vec<T, A>>.own(currentThread, w) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.0 == Option::None &*& (result.1).0 == value &*& (result.1).1 == Option::Some(replacement);
@*/
//@ on_unwind_ens false;
{
    //@ std::ptr::NonNull_Sized_as_ptr(v.buf.inner.ptr);
    //@ let b = v.buf.inner.ptr.as_ptr();
    //@ let p = b as *T;
    //@ let size = std::mem::size_of::<T>();
    //@ let cap = raw_vec::logical_capacity(v.buf.inner.cap, size);
    //@ if size == 0 { assert cap == usize::MAX; } else { assert cap == 0; }
    //@ size_align::<T>();
    //@ std::alloc::Layout_repeat_size_aligned_intro(std::alloc::Layout::new::<T>(), cap);
    //@ close raw_vec::RawVecInner(currentThread, v.buf.inner, std::alloc::Layout::new::<T>(), id, b, cap);
    //@ close raw_vec::RawVec(currentThread, v.buf, id, p, cap);
    //@ close Vec(currentThread, v, id, p, cap, 0);
    //@ close array_at_lft(id.lft, p, 0, nil);
    //@ close foreach::<T>(nil, own(currentThread));
    //@ close array_at_lft_(id.lft, b, 0, nil);
    //@ u8s_at_lft__to_array_at_lft_::<T>(p, cap);
    let empty = x.pop();
    let pair = crate::round_trip::round_trip(x, value, replacement);
    //@ assert *x |-> ?w;
    //@ open Vec(currentThread, w, id, p, cap, 0);
    //@ close Vec(currentThread, w, id, p, cap, 0);
    //@ close <vec::Vec<T, A>>.own(currentThread, w);
    (empty, (pair.original, pair.popped))
}
