// Start with exclusive access to the allocator and the whole allocation.
// Transfer the buffer, shorten its allocator borrow, then exercise the
// checked push, replacement and pop on the returned vector.
#[cfg(panic = "abort")]
unsafe fn lend_round_trip<'a, 'b: 'a, T, A: Allocator>(
    ptr: core::ptr::NonNull<u8>, cap: core::num::niche_types::UsizeNoHighBit, n: usize,
    owner: &'b mut A, value: T, replacement: T,
) -> Returned<Vec<T, &'a A>, Returned<T, Option<T>>>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('a, 'b) == true &*&
    vec::buffer_parts::<T, A>(currentThread, ptr, cap, owner, ?id, ?p, ?capacity) &*& n <= capacity &*&
    lifetime_inclusion('a, id.lft) == true &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('b) &*&
    std::alloc::Allocator::<&'b A>(currentThread, result.original.buf.inner.alloc, id) &*&
    result.original.buf.inner.ptr == ptr &*& result.original.buf.inner.cap == cap &*&
    vec::return_allocator(currentThread, owner, id, 'b) &*&
    Vec::<T, &'a A>(currentThread, result.original, id, p, capacity, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, if n == capacity { spare } else { cons(some(replacement), tail(spare)) }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.popped.original == value &*& result.popped.popped == Option::Some(replacement);
@*/
{
    let mut w = unsafe { crate::vec::lend_short/*@::<'a, 'b, T, A>@*/(ptr, cap, n, owner) };
    //@ close_points_to(&w);
    let answer;
    {
        //@ let_lft 'slot = func_lft;
        answer = unsafe { through_field/*@::<'slot, 'a, T, A>@*/(&mut w, value, replacement) };
    }
    //@ open_points_to(&w);
    Returned { original: w, popped: answer }
}

// In the abort configuration no unwinding can drop the temporary header.
// Return every buffer permission to the parts from which it was built.
#[cfg(panic = "abort")]
pub(crate) unsafe fn scoped_buffer<T, A: Allocator>(
    ptr: core::ptr::NonNull<u8>, cap: core::num::niche_types::UsizeNoHighBit, n: usize,
    owner: &mut A, value: T, replacement: T,
) -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*&
    vec::buffer_parts::<T, A>(currentThread, ptr, cap, owner, ?id, ?p, ?capacity) &*& n <= capacity &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*&
    vec::buffer_parts::<T, A>(currentThread, ptr, cap, owner, id, p, capacity) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, if n == capacity { spare } else { cons(some(replacement), tail(spare)) }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
{
    //@ let t = currentThread;
    //@ let outer = begin_lifetime();
    //@ let b = lifetime_intersection(func_lft, outer);
    //@ close_lifetime_intersection_token(1, func_lft, outer);
    let answer;
    {
        //@ let_lft 'b = b;
        //@ let inner = begin_lifetime();
        //@ let k = lifetime_intersection(b, inner);
        //@ assert [?f]lifetime_token(b);
        //@ close_lifetime_intersection_token(f/2, b, inner);
        {
            //@ let_lft 'a = k;
            // Prove the allocator reference fits inside this allocation
            // before transferring the buffer to the temporary Vec.
            //@ open vec::buffer_parts::<T, A>(t, ptr, cap, owner, id, p, capacity);
            //@ lifetime_inclusion_trans(k, b, func_lft);
            //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<A>());
            //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
            //@ close vec::buffer_parts::<T, A>(t, ptr, cap, owner, id, p, capacity);
            let pair = unsafe { lend_round_trip/*@::<'a, 'b, T, A>@*/(ptr, cap, n, owner, value, replacement) };
            let _retired = core::mem::ManuallyDrop::new(pair.original);
            answer = pair.popped;
            //@ assert Vec::<T, &'a A>(t, ?v, id, p, capacity, n);
            //@ open Vec::<T, &'a A>(t, v, id, p, capacity, n);
            //@ open raw_vec::RawVec::<T, &'a A>(t, v.buf, id, p, capacity);
            //@ open raw_vec::RawVecInner::<&'a A>(t, v.buf.inner, _, id, _, capacity);
            //@ leak std::alloc::Allocator::<&'a A>(t, v.buf.inner.alloc, id);
            //@ leak std::alloc::Allocator::<&'b A>(t, v.buf.inner.alloc, id);
        }
        //@ open_lifetime_intersection_token(f/2, b, inner);
        //@ end_lifetime(inner);
    }
    //@ open_lifetime_intersection_token(1, func_lft, outer);
    //@ end_lifetime(outer);
    //@ lifetime_intersection_symm(func_lft, outer);
    //@ close_lifetime_intersection_dead_token(outer, func_lft);
    //@ vec::recover_allocator(t, owner, id, b);
    //@ assert *owner |-> ?a;
    //@ close raw_vec::RawVecInner(t, raw_vec::RawVecInner::<A> { ptr: ptr, cap: cap, alloc: a }, std::alloc::Layout::new::<T>(), id, p as *u8, capacity);
    //@ close vec::buffer_parts::<T, A>(t, ptr, cap, owner, id, p, capacity);
    answer
}
