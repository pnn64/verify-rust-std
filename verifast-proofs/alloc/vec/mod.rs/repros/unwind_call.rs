// Apply the checked unwind clauses of the covariant round trip to a
// temporary header. Only this test library exposes the wrapper.
// ANSWER

lem enter<'a, T, A>(t: thread_id_t, x: *Vec<T, &'a A>, value: T, replacement: T)
    req thread_token(t) &*& *x |-> ?v &*&
        vec::active::<'a, T, A>(t, ?owner, ?old, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?b, v) &*&
        <T>.own(t, value) &*& <T>.own(t, replacement);
    ens vec::suspended::<T, A>(t, owner, old, id, b) &*& old.len == n &*&
        lifetime_inclusion('a, id.lft) == true &*& 0 <= n &*&
        v.buf.inner.ptr == old.buf.inner.ptr &*& v.buf.inner.cap == old.buf.inner.cap &*&
        INTERNAL_PRE
{
    open vec::active::<'a, T, A>(t, owner, old, id, p, cap, n, xs, spare, b, v);
}

lem success<'a, T, A>(t: thread_id_t, x: *Vec<T, &'a A>, value: T, replacement: T,
                      v: Vec<T, &'a A>, id: std::alloc::alloc_id_t, p: *T, cap: usize,
                      n: usize, xs: list<T>, spare: list<option<T>>, out: Answer<T>)
    req vec::suspended::<T, A>(t, ?owner, ?old, id, ?b) &*& old.len == n &*&
        lifetime_inclusion('a, id.lft) == true &*& 0 <= n &*& v.len == n &*&
        v.buf.inner.ptr == old.buf.inner.ptr &*& v.buf.inner.cap == old.buf.inner.cap &*&
        INTERNAL_POST
    ens thread_token(t) &*& *x |-> ?ended &*&
        vec::returned_buffer(t, owner, old, id, p, cap, n, xs,
                     if n == cap { spare } else { cons(some(replacement), tail(spare)) }, b) &*&
        <round_trip::Answer<T>>.own(t, out) &*& out == answer(value, replacement);
{
    close vec::active::<'a, T, A>(t, owner, old, id, p, cap, n, xs, if n == cap { spare } else { cons(some(replacement), tail(spare)) }, b, w);
    vec::retire::<'a, T, A>(t, owner, w);
    close <std::option::Option<T>>.own(t, out.pair.popped);
    close <returned::Returned<T, std::option::Option<T>>>.own(t, out.pair);
    close <round_trip::Answer<T>>.own(t, out);
}

lem failure<'a, T, A>(t: thread_id_t, x: *Vec<T, &'a A>, replacement: T,
                      v: Vec<T, &'a A>, id: std::alloc::alloc_id_t, p: *T, cap: usize,
                      n: usize, xs: list<T>, spare: list<option<T>>)
    req vec::suspended::<T, A>(t, ?owner, ?old, id, ?b) &*& old.len == n &*&
        lifetime_inclusion('a, id.lft) == true &*& 0 <= n &*& v.len == n &*&
        v.buf.inner.ptr == old.buf.inner.ptr &*& v.buf.inner.cap == old.buf.inner.cap &*&
        INTERNAL_UNWIND
    ens thread_token(t) &*& *x |-> ?ended &*&
        vec::returned_buffer(t, owner, old, id, p, cap, n, xs, ?after, b) &*&
        (after == spare || n < cap && after == cons(some(replacement), tail(spare))) == true;
{
    if h == 1 {
        vec::restore_header(x, 1, before);
    } else {
        assert [1/2](*x |-> ?shorter);
        vec::restore_header(header, 1/2, shorter);
        end_ref_readonly(header);
        assert *x |-> ?next;
        vec::Vec_inv();
        vec::retire_last(t, id.lft, p, len, cap);
        open Vec(t, before, id, p, cap, len);
        close Vec(t, next, id, p, cap, n);
        take_prefix(xs, [replacement]);
        nth_append_r(xs, [replacement], 0);
    }
    assert *x |-> ?last;
    assert array_at_lft_(id.lft, p + n, cap - n,
                         if h == 1 { spare } else { cons(some(replacement), tail(spare)) });
    close vec::active::<'a, T, A>(t, owner, old, id, p, cap, n, xs, if h == 1 { spare } else { cons(some(replacement), tail(spare)) }, b, last);
    vec::retire::<'a, T, A>(t, owner, last);
}
@*/

pub unsafe fn apply<'a, T, A: Allocator>(x: *mut Vec<T, &'a A>, value: T, replacement: T)
    -> Answer<T>
// FUNCTIONAL
{
    // Move both T values across the lifetime binding together. Each
    // take starts from Some and leaves only None for implicit drop.
    let mut inputs = Some(Returned { original: value, popped: replacement });
    let mut result = None;
    {
        //@ let_lft 'slot = func_lft;
        //@ close <std::option::Option<returned::Returned<T, T>>>.own(currentThread, Option::None);
        //@ close <std::option::Option<returned::Returned<T, std::option::Option<T>>>>.own(currentThread, Option::None);
        let args = inputs.take().unwrap();
        result = Some(unsafe { through_field/*@::<'slot, 'a, T, A>@*/(&mut *x, args.original, args.popped) });
    }
    //@ close <std::option::Option<returned::Returned<T, std::option::Option<T>>>>.own(currentThread, Option::None);
    Answer { pair: result.take().unwrap() }
}
