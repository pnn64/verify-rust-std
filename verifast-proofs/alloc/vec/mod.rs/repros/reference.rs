#![no_std]

// A probe for the translation of &mut, with full access to a valid place.
// No fresh reference token is needed to return the same address.
pub unsafe fn reference<'a, T>(p: *mut T) -> &'a mut T
//@ req *p |-> ?v;
//@ ens result == p &*& *result |-> v;
//@ on_unwind_ens false;
{
    unsafe { &mut *p }
}
