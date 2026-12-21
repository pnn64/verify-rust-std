#![no_std]

// Even making the implied bound explicit does not give the proof this fact.
pub fn identity<'a, T: 'a>(p: &'a mut T) -> &'a mut T
//@ req [?q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, p)) &*& lifetime_inclusion('a, lft_of_type::<T>()) == true;
//@ ens [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, p)) &*& result == p;
//@ on_unwind_ens false;
{
    p
}
