#![no_std]

// The outer reference borrows a value carrying a named lifetime.
pub struct Tagged<'b, T> {
    pub value: T,
    pub marker: core::marker::PhantomData<&'b T>,
}

pub fn tagged<'a, 'b, T>(p: &'a mut Tagged<'b, T>) -> &'a mut Tagged<'b, T>
/*@
req [?q]lifetime_token('a) &*& full_borrow('a, Tagged_full_borrow_content::<'b, T>(currentThread, p)) &*&
    lifetime_inclusion('a, 'b) == true;
@*/
/*@
ens [q]lifetime_token('a) &*& full_borrow('a, Tagged_full_borrow_content::<'b, T>(currentThread, p)) &*& result == p;
@*/
//@ on_unwind_ens false;
{
    p
}

// The allocator invariant is indexed by the type of the reference.
// Check what it gives before trying to use the reference lifetime itself.
/*@
lem borrowed_allocator<'a, A>()
    req std::alloc::Allocator::<&'a A>(?t, ?alloc, ?id);
    ens std::alloc::Allocator::<&'a A>(t, alloc, id) &*& lifetime_inclusion(lft_of_type::<&'a A>(), id.lft) == true;
{
    std::alloc::Allocator_inv::<&'a A>();
}
@*/

// The allocator invariant covers the type lifetime. Global_alloc_id
// remains abstract even for the standard allocator.
/*@
lem global_backing(t: thread_id_t)
    req true;
    ens std::alloc::Allocator(t, std::alloc::Global {}, std::alloc::Global_alloc_id) &*&
        lifetime_inclusion(lft_of_type::<std::alloc::Global>(), std::alloc::Global_alloc_id.lft) == true;
{
    std::alloc::produce_Allocator_Global(t);
    std::alloc::Allocator_inv::<std::alloc::Global>();
}
@*/

// Rust shortens the reference without changing its address. Storing
// such elements in a Vec also requires reasoning about both layouts.
pub fn shorter<'a, 'b: 'a, T>(v: &'b mut T) -> &'a mut T
//@ req lifetime_inclusion('a, 'b) == true &*& full_borrow('b, <T>.full_borrow_content(currentThread, v));
//@ ens full_borrow('a, <T>.full_borrow_content(currentThread, result)) &*& result == v;
//@ on_unwind_ens false;
{
    //@ full_borrow_mono('b, 'a, <T>.full_borrow_content(currentThread, v));
    v
}

// Separate the ownership of a shorter reference from the original
// type used to decode the slot. There is only one full borrow.
/*@
lem shorten_slot<'a, 'b, T>(t: thread_id_t, k: lifetime_t, s: * &'b mut T)
    req points_to_at_lft(k, s, ?p) &*& lifetime_inclusion('a, 'b) == true &*&
        full_borrow('b, <T>.full_borrow_content(t, p));
    ens points_to_at_lft(k, s, p) &*& <&'a mut T>.own(t, p);
{
    open points_to_at_lft(k, s, p);
    to_u8s__at_lft::<&'b mut T>(s);
    assert array_at_lft_(k, s as *u8, _, ?bs);
    full_borrow_mono('b, 'a, <T>.full_borrow_content(t, p));
    close_ref_mut_own::<'a, T>(t, p);
    assert of_u8s_::<&'b mut T>(bs) == some(p);
    from_u8s__at_lft::<&'b mut T>(s);
    close points_to_at_lft(k, s, p);
}

// At entry each initialized reference has a full borrow at 'b.
// The result carries one shorter reference permission per address.
// The array itself is still typed at 'b.
pred_ctor exclusive<'b, T>(t: thread_id_t)(p: &'b mut T) =
    full_borrow('b, <T>.full_borrow_content(t, p));

fix shorter_refs<'a, 'b, T>(xs: list<&'b mut T>) -> list<&'a mut T> {
    match xs {
        nil => nil,
        cons(x, rest) => cons(x, shorter_refs::<'a, 'b, T>(rest))
    }
}

lem shorten_prefix<'a, 'b, T>(t: thread_id_t, k: lifetime_t, s: * &'b mut T, n: usize)
    req array_at_lft(k, s, n, ?xs) &*& lifetime_inclusion('a, 'b) == true &*& foreach(xs, exclusive::<'b, T>(t));
    ens array_at_lft(k, s, n, xs) &*& foreach(shorter_refs::<'a, 'b, T>(xs), own(t));
{
    open array_at_lft(k, s, n, xs);
    open foreach(xs, exclusive::<'b, T>(t));
    match xs {
        nil => {}
        cons(p, rest) => {
            open exclusive::<'b, T>(t)(p);
            shorten_slot::<'a, 'b, T>(t, k, s);
            close own::<&'a mut T>(t)(p);
            shorten_prefix::<'a, 'b, T>(t, k, s + 1, n - 1);
        }
    }
    close foreach(shorter_refs::<'a, 'b, T>(xs), own(t));
    close array_at_lft(k, s, n, xs);
}
@*/
