/*@
fix inner_fields<A0, A1>(v: RawVecInner<A0>) -> RawVecInner<A1> {
    RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) }
}

lem preserve_pointer(v: std::ptr::NonNull<u8>)
    req true;
    ens upcast::<std::ptr::NonNull<u8>, std::ptr::NonNull<u8>>(v) == v;
{
    let w = upcast::<std::ptr::NonNull<u8>, std::ptr::NonNull<u8>>(v);
    std::ptr::NonNull_upcast::<u8, u8>(v);
    assert w.as_ptr() == v.as_ptr();
    std::ptr::NonNull_new_as_ptr(w);
    std::ptr::NonNull_new_as_ptr(v);
}

lem observe_inner<A0, A1>(v: RawVecInner<A0>, size: usize)
    req size == 0 || inner_fields::<A0, A1>(v).cap.as_inner() == v.cap.as_inner();
    ens same_buffer(v, inner_fields::<A0, A1>(v), size) == true &*&
        inner_fields::<A0, A1>(v).ptr == v.ptr;
{
    preserve_pointer(v.ptr);
}

// For a nonzero stride the numeric capacity remains a premise.
lem move_raw_fields<T0, T1, A0, A1>()
    req RawVec_resources::<T0, A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        (std::mem::size_of::<T0>() == 0 || inner_fields::<A0, A1>(v.inner).cap.as_inner() == v.inner.cap.as_inner()) == true;
    ens RawVec_resources::<T1, A1>(t, RawVec::<T1, A1> { inner: inner_fields::<A0, A1>(v.inner) });
{
    open RawVec_resources::<T0, A0>(t, v);
    assert RawVec(t, v, ?id, ?p, ?cap);
    let w = RawVec::<T1, A1> { inner: inner_fields::<A0, A1>(v.inner) };
    observe_inner::<A0, A1>(v.inner, std::mem::size_of::<T0>());
    move_buffer::<T0, T1, A0, A1>(w);
    move_spare::<T0, T1>(id.lft, p, cap);
    close RawVec_resources::<T1, A1>(t, w);
}
@*/
