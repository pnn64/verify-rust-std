#![no_std]
use core::ptr::NonNull;

pub unsafe fn cast<T>(p: NonNull<u8>) -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() == p.as_ptr() as *T;
//@ on_unwind_ens false;
{
    //@ std::ptr::NonNull_Sized_as_ptr(p);
    p.cast()
}
