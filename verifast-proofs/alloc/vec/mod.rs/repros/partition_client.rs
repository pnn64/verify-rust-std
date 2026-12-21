// The view carries one &mut Vec and only ordinary storage resources.
// The driver inserts the one-slot unwind and cleanup proof at the two
// markers below. See LICENSE-VeriFast for the underlying borrow rules.
fn keep_prefix<'a, T, A: Allocator>(view: Loan<'a, T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& *view.ptr |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?spare) &*&
    vec::saved_tail(id.lft, p, n, cap, ?rest) &*& v.len == n &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *view.ptr |-> ?w &*& w.len == n &*& w.buf == v.buf &*&
    Vec(currentThread, w, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 },
        if n == cap { spare } else { cons(some(replacement), tail(spare)) }) &*&
    vec::saved_tail(id.lft, p, n, cap, rest) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
/*@
on_unwind_ens
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    vec::saved_tail(id.lft, p, n, cap, rest) &*&
    ROUND_TRIP_UNWIND
@*/
/*@
VIEW_PROTOTYPE
@*/
{
    round_trip/*@::<T, A, 'a>@*/(view.ptr, value, replacement)
}
