// Appended to round_trip.rs in the abort check. Both the original
// header and all permissions for the same element storage are preserved.
unsafe fn shorten_round_trip<'a, 'b: 'a, T, A: Allocator>(v: Vec<T, &'b A>, value: T, replacement: T)
    -> Returned<Vec<T, &'a A>, Returned<T, Option<T>>>
/*@
req thread_token(currentThread) &*& lifetime_inclusion('a, 'b) == true &*&
    Vec::<T, &'b A>(currentThread, v, ?id, ?p, ?cap, ?n) &*& v.len == n &*&
    [_]std::alloc::Allocator_share('b, currentThread, v.buf.inner.alloc, id) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*&
    std::alloc::Allocator::<&'b A>(currentThread, v.buf.inner.alloc, id) &*&
    result.original == vec::shorter::<'a, 'b, T, A>(v) &*&
    Vec::<T, &'a A>(currentThread, result.original, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, if n == cap { spare } else { cons(some(replacement), tail(spare)) }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.popped.original == value &*& result.popped.popped == Option::Some(replacement);
@*/
{
    let mut w = unsafe { crate::vec::shorten/*@::<'a, 'b, T, A>@*/(v) };
    //@ close_points_to(&w);
    let out = unsafe { vf_round_trip(&mut w, value, replacement) };
    //@ open_points_to(&w);
    Returned { original: w, popped: out }
}
