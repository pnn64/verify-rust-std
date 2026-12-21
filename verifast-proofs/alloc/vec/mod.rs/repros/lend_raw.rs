// The caller brings the allocator in a separate location and transfers
// the buffer once. No reference allocator or shared permission is given.
pub(crate) unsafe fn lend_raw<'b, T, A: Allocator>(
    ptr: NonNull<u8>, cap: Cap, owner: &'b mut A,
) -> RawVec<T, &'b A>
/*@
req [?q]lifetime_token('b) &*& *owner |-> ?a &*&
    RawVecInner(currentThread, RawVecInner::<A> { ptr: ptr, cap: cap, alloc: a }, Layout::new::<T>(), ?id, ?base, ?capacity);
@*/
/*@
ens [q]lifetime_token('b) &*& RawVec(currentThread, result, id, base as *T, capacity) &*&
    result.inner.ptr == ptr &*& result.inner.cap == cap &*&
    [_]std::alloc::Allocator_share('b, currentThread, result.inner.alloc, id) &*&
    borrow_end_token('b, std::alloc::Allocator_full_borrow_content_::<A>(currentThread, owner, id));
@*/
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ open RawVecInner(t, _, _, id, base, capacity);
    //@ std::alloc::close_Allocator_full_borrow_content_(t, owner);
    //@ let content = std::alloc::Allocator_full_borrow_content_(t, owner, id);
    //@ borrow('b, content);
    //@ std::alloc::share_Allocator_full_borrow_content_('b, t, owner, id);
    //@ let p = precreate_ref(owner);
    //@ std::alloc::init_ref_Allocator_share('b, t, p);
    //@ open_frac_borrow('b, ref_initialized_::<A>(p), q);
    //@ open [?f]ref_initialized_::<A>(p)();
    let shared = &*owner;
    //@ close [f]ref_initialized_::<A>(p)();
    //@ close_frac_borrow(f, ref_initialized_::<A>(p));
    //@ std::alloc::close_Allocator_ref::<'b, A>(t, p);
    let buf = RawVec { inner: RawVecInner { ptr, cap, alloc: shared }, _marker: PhantomData };
    //@ close RawVecInner::<&'b A>(t, buf.inner, Layout::new::<T>(), id, base, capacity);
    //@ close RawVec::<T, &'b A>(t, buf, id, base as *T, capacity);
    buf
}

// The caller holds the complete vector. Lend its buffer and take the
// allocator from its real field. Restore the header before returning.
#[cfg(panic = "abort")]
pub(crate) unsafe fn scoped_raw<T, A: Allocator>(
    buf: &mut RawVec<T, A>, n: usize, value: T, replacement: T,
) -> crate::returned::Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& *buf |-> ?v &*& RawVec(currentThread, v, ?id, ?p, ?capacity) &*& n <= capacity &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *buf |-> ?w &*& RawVec(currentThread, w, id, p, capacity) &*&
    w.inner.ptr == v.inner.ptr &*& w.inner.cap == v.inner.cap &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, if n == capacity { spare } else { cons(some(replacement), tail(spare)) }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == std::option::Option::Some(replacement);
@*/
{
    //@ let t = currentThread;
    //@ open RawVec(t, v, id, p, capacity);
    //@ open_points_to(buf);
    //@ open_points_to(&(*buf).inner);
    //@ let owner = &(*buf).inner.alloc;
    //@ close vec::buffer_parts::<T, A>(t, v.inner.ptr, v.inner.cap, owner, id, p, capacity);
    let out = unsafe {
        crate::round_trip::scoped_buffer(
            buf.inner.ptr, buf.inner.cap, n, &mut buf.inner.alloc, value, replacement,
        )
    };
    //@ open vec::buffer_parts::<T, A>(t, v.inner.ptr, v.inner.cap, owner, id, p, capacity);
    //@ close_points_to(&(*buf).inner);
    //@ close_points_to(buf);
    //@ assert *buf |-> ?w;
    //@ close RawVec(t, w, id, p, capacity);
    out
}
