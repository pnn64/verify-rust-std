#![no_std]

// Standalone diagnostic for the pre-existing RawVec warning.
/*@
lem maybe_size<T>()
    req true;
    ens std::mem::size_of::<std::mem::MaybeUninit<T>>() == std::mem::size_of::<T>();
{
    if std::mem::size_of::<T>() == 0 {
        assert std::mem::size_of::<std::mem::MaybeUninit<T>>() == 0;
    }
}
@*/
