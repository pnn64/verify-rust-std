// Keep both parameters abstract when proving the comparison.
fn same_layout<U, V>() -> bool
//@ req true;
/*@
ens result == (std::mem::size_of::<U>() == std::mem::size_of::<V>() &&
               std::mem::align_of::<U>() == std::mem::align_of::<V>());
@*/
//@ on_unwind_ens false;
{
    core::mem::size_of::<U>() == core::mem::size_of::<V>()
        && core::mem::align_of::<U>() == core::mem::align_of::<V>()
}

// Explicit Rust and ghost arguments name the very same two types.
fn refs_match<'a, 'b, T: 'a + 'b>() -> bool
//@ req true;
/*@
ens result == (std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &&
               std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>());
@*/
//@ on_unwind_ens false;
{
    same_layout::<&'a mut T, &'b mut T>/*@::<&'a mut T, &'b mut T>@*/()
}
