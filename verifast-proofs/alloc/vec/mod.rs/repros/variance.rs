#![no_std]

// Even a length bound for a covariant buffer needs transport to the supertype.
pub struct Prefix<T> {
    ptr: *const T,
    len: usize,
}

/*@
pred<T> <Prefix<T>>.own(t, v) = v.len <= std::mem::MAX_SLICE_LEN::<T>();

lem Prefix_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        <Prefix<T0>>.own(?t, ?v);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*&
        <Prefix<T1>>.own(t, Prefix::<T1> { ptr: v.ptr as *T1, len: upcast(v.len) });
{
    open <Prefix<T0>>.own(t, v);
    close <Prefix<T1>>.own(t, Prefix::<T1> { ptr: v.ptr as *T1, len: upcast(v.len) });
}
@*/
