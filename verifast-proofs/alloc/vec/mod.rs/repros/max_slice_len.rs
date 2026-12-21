#![no_std]
#![feature(sized_type_properties)]
use core::mem::SizedTypeProperties;

pub fn maximum<T>() -> usize
//@ req true;
//@ ens result == std::mem::MAX_SLICE_LEN::<T>();
//@ on_unwind_ens false;
{
    T::MAX_SLICE_LEN
}
