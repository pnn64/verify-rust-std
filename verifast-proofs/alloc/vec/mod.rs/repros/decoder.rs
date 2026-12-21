
/*@
lem derive_decoder<T0, T1>(bs: list<option<u8>>, x: T0)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        length(bs) == std::mem::size_of::<T0>() &*& of_u8s_::<T0>(bs) == some(x) &*& <T0>.own(?t, x);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& <T1>.own(t, upcast::<T0, T1>(x)) &*&
        of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x));
{
    own_mono::<T0, T1>(t, x);
    assert of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x));
}
@*/
