// Appended to the covariant raw_vec module by transport.sh.
// The driver checks this predicate against the actual RawVec.own body.
/*@
pred RawVec_resources<T, A>(t: thread_id_t, self_: RawVec<T, A>) =
    RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);

// Only compare projections used in RawVecInner. Capacity is logical, so
// the stored capacity bits are irrelevant when the element is zero-sized.
fix same_buffer<A0, A1>(x: RawVecInner<A0>, y: RawVecInner<A1>, size: usize) -> bool {
    y.ptr.as_ptr() == x.ptr.as_ptr() &&
    (size == 0 || y.cap.as_inner() == x.cap.as_inner()) &&
    y.alloc == upcast::<A0, A1>(x.alloc)
}

lem move_buffer<T0, T1, A0, A1>(w: RawVec<T1, A1>)
    req RawVec::<T0, A0>(?t, ?v, ?id, ?p, ?cap) &*& is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        same_buffer(v.inner, w.inner, std::mem::size_of::<T0>()) == true;
    ens RawVec::<T1, A1>(t, w, id, p as *T1, cap);
{
    open RawVec(t, v, id, p, cap);
    open RawVecInner(t, v.inner, _, _, _, _);
    std::alloc::Allocator_upcast::<A0, A1>(v.inner.alloc);
    close RawVecInner(t, w.inner, Layout::new::<T1>(), id, v.inner.ptr.as_ptr(), cap);
    close RawVec(t, w, id, p as *T1, cap);
}
// Spare slots have no value-level obligations, including at a ZST stride.
lem move_spare<T0, T1>(k: lifetime_t, p: *T0, count: usize)
    req std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        array_at_lft_(k, p, count, _);
    ens array_at_lft_(k, p as *T1, count, _);
{
    array_at_lft__to_u8s_at_lft_::<T0>(p, count);
    u8s_at_lft__to_array_at_lft_::<T1>(p as *T1, count);
}

// Same fieldwise result as the required RawVec_own_mono, conditional
// on layout and the three observations of the converted inner header.
lem move_raw_ownership<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        RawVec_resources::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        same_buffer::<A0, A1>(v.inner, upcast(v.inner), std::mem::size_of::<T0>()) == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        RawVec_resources::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    open RawVec_resources::<T0, A0>(t, v);
    assert RawVec(t, v, ?id, ?p, ?cap);
    let w = RawVec::<T1, A1> { inner: upcast(v.inner) };
    move_buffer::<T0, T1, A0, A1>(w);
    move_spare::<T0, T1>(id.lft, p, cap);
    close RawVec_resources::<T1, A1>(t, w);
}
@*/
