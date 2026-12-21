/*@
// The buffer and the allocator have one identity. Keep it visible
// while moving the reference into a vector and shortening its lifetime.
pred buffer_parts<T, A>(t: thread_id_t, ptr: std::ptr::NonNull<u8>, cap: std::num::niche_types::UsizeNoHighBit,
                       owner: *A, id: alloc_id_t, base: *T, capacity: usize) =
    *owner |-> ?a &*&
    raw_vec::RawVecInner(t, raw_vec::RawVecInner::<A> { ptr: ptr, cap: cap, alloc: a },
                        Layout::new::<T>(), id, ?p, capacity) &*& base == p as *T;

pred return_allocator<A>(t: thread_id_t, owner: *A, id: alloc_id_t, k: lifetime_t) =
    borrow_end_token(k, std::alloc::Allocator_full_borrow_content_::<A>(t, owner, id));

lem recover_allocator<A>(t: thread_id_t, owner: *A, id: alloc_id_t, k: lifetime_t)
    nonghost_callers_only
    req return_allocator(t, owner, id, k) &*& [_]lifetime_dead_token(k);
    ens *owner |-> ?a &*& std::alloc::Allocator(t, a, id);
{
    open return_allocator(t, owner, id, k);
    borrow_end(k, std::alloc::Allocator_full_borrow_content_(t, owner, id));
    std::alloc::open_Allocator_full_borrow_content_(t, owner, id);
}
@*/

pub(crate) unsafe fn lend_short<'a, 'b: 'a, T, A: Allocator>(
    ptr: NonNull<u8>, cap: core::num::niche_types::UsizeNoHighBit, n: usize, owner: &'b mut A,
) -> Vec<T, &'a A>
/*@
req [?q]lifetime_token('b) &*& lifetime_inclusion('a, 'b) == true &*&
    buffer_parts::<T, A>(currentThread, ptr, cap, owner, ?id, ?p, ?capacity) &*& n <= capacity &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, ?spare);
@*/
/*@
ens [q]lifetime_token('b) &*&
    Vec::<T, &'a A>(currentThread, result, id, p, capacity, n) &*& result.len == n &*&
    result.buf.inner.ptr == ptr &*& result.buf.inner.cap == cap &*&
    std::alloc::Allocator::<&'b A>(currentThread, result.buf.inner.alloc, id) &*&
    return_allocator(currentThread, owner, id, 'b) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, spare);
@*/
//@ on_unwind_ens false;
{
    //@ open buffer_parts::<T, A>(currentThread, ptr, cap, owner, id, p, capacity);
    let buf = unsafe { crate::raw_vec::lend_raw/*@::<T, A, 'b>@*/(ptr, cap, owner) };
    //@ close return_allocator(currentThread, owner, id, 'b);
    let v: Vec<T, &'b A> = Vec { buf, len: n };
    //@ close Vec::<T, &'b A>(currentThread, v, id, p, capacity, n);
    //@ shorten_header::<'a, 'b, T, A>(currentThread, v);
    v
}

// A full client with an existing vector and an arbitrary allocator.
// No allocator share, type interpretation, token or region bound is input.
#[cfg(panic = "abort")]
pub(crate) unsafe fn existing<'x, T, A: Allocator>(x: &'x mut Vec<T, A>, value: T, replacement: T)
    -> crate::returned::Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& *x |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?capacity, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& Vec(currentThread, w, id, p, capacity, n) &*&
    w.buf.inner.ptr == v.buf.inner.ptr &*& w.buf.inner.cap == v.buf.inner.cap &*& w.len == v.len &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, if n == capacity { spare } else { cons(some(replacement), tail(spare)) }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
{
    //@ open Vec(currentThread, v, id, p, capacity, n);
    //@ open_points_to(x);
    //@ close_points_to(&(*x).buf);
    let out = unsafe { crate::raw_vec::scoped_raw(&mut x.buf, x.len, value, replacement) };
    //@ open_points_to(&(*x).buf);
    //@ close_points_to(x);
    //@ assert *x |-> ?w;
    //@ close Vec(currentThread, w, id, p, capacity, n);
    out
}
