// Parts of the construction client checked separately with unwind enabled.
// construct.sh appends this file to the temporary indexed module.
unsafe fn build<'r, T, A: Allocator>(buf: RawVec<T, A>, n: usize) -> Vec<'r, T, A>
/*@
req lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    RawVec(currentThread, buf, ?id, ?p, ?cap) &*& n <= cap &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare);
@*/
/*@
ens result.buf == buf &*& result.len == n &*& Vec(currentThread, result, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, spare);
@*/
//@ on_unwind_ens false;
{
    let x = Vec::<'r, T, A> { buf, len: n, marker: PhantomData };
    //@ close Vec::<'r, T, A>(currentThread, x, id, p, cap, n);
    x
}

// Rust drops the pending result if dropping the vector panics.
unsafe fn finish<V, P>(v: V, pending: P) -> P
//@ req thread_token(currentThread) &*& <V>.own(currentThread, v) &*& <P>.own(currentThread, pending);
//@ ens thread_token(currentThread) &*& <P>.own(currentThread, result) &*& result == pending;
//@ on_unwind_ens thread_token(currentThread);
{
    core::mem::drop(v);
    pending
}

// The caller knows the old length and allocator bound before the call.
// Use the actual postcondition of the safe client for all other resources.
/*@
pred failed<'r, T, A>(t: thread_id_t, x: *Vec<'r, T, A>, v: Vec<'r, T, A>,
                     id: alloc_id_t, p: *T, cap: usize, n: usize,
                     xs: list<T>, spare: list<option<T>>, replacement: T) =
    lifetime_inclusion('r, lft_of_type::<A>()) == true &*& v.len == n &*& 0 <= n &*&
    // ROUND_TRIP_UNWIND

// A true result identifies a pop unwind after the replacement was written.
lem recover<'r, T, A>(t: thread_id_t, x: *Vec<'r, T, A>) -> bool
    req failed::<'r, T, A>(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?replacement);
    ens thread_token(t) &*& *x |-> ?w &*& w.len == n &*& w.buf == v.buf &*&
        lifetime_inclusion('r, lft_of_type::<A>()) == true &*& Vec(t, w, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, ?tail_) &*&
        if result { n < cap &*& tail_ == cons(some(replacement), tail(spare)) } else { tail_ == spare };
{
    open failed(t, x, v, id, p, cap, n, xs, spare, replacement);
    assert Vec(t, ?before, id, p, cap, ?len);
    assert [?h]struct_Vec_padding(?header);
    if h == 1 {
        restore_header::<'r, T, A>(x, 1, before);
        return false;
    } else {
        assert [1/2](*x |-> ?shorter);
        restore_header::<'r, T, A>(header, 1/2, shorter);
        end_ref_readonly(header);
        assert *x |-> ?w;
        Vec_inv::<'r, T, A>();
        retire_last(t, id.lft, p, len, cap);
        open Vec(t, before, id, p, cap, len);
        close Vec(t, w, id, p, cap, n);
        round_trip::take_prefix(xs, [replacement]);
        nth_append_r(xs, [replacement], 0);
        return true;
    }
}
@*/

// This is an independent call to the primitive required by implicit drop.
// The storage for the header belongs to the caller on both exits.
unsafe fn cleanup<'r, T, A: Allocator>(x: *mut Vec<'r, T, A>)
//@ req failed::<'r, T, A>(currentThread, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?replacement);
//@ ens thread_token(currentThread) &*& *x |-> _;
//@ on_unwind_ens thread_token(currentThread) &*& *x |-> _;
{
    //@ recover::<'r, T, A>(currentThread, x);
    //@ assert *x |-> ?w;
    //@ close <Vec<'r, T, A>>.own(currentThread, w);
    unsafe { core::ptr::drop_in_place(x) }
}
