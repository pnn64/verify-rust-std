// Wrap the exact pair so the external interface can name the result
// without exposing the representation of Option. The three lemmas
// prove the exported contract from the functional clauses of round_trip.
// modular.py inserts those clauses and exports the opposite sides of
// the same lemmas after the provider has passed verification.
pub struct Answer<T> {
    pub pair: Returned<T, Option<T>>,
}

/*@
fix answer<T>(original: T, replacement: T) -> Answer<T> {
    Answer::<T> { pair: returned::Returned::<T, std::option::Option<T>> {
        original: original, popped: Option::Some(replacement) } }
}

lem enter<'r, T, A>(t: thread_id_t, x: *Vec<'r, T, A>, value: T, replacement: T)
    req thread_token(t) &*& *x |-> ?v &*& <indexed::Vec<'r, T, A>>.own(t, v) &*&
        <T>.own(t, value) &*& <T>.own(t, replacement);
    ens lifetime_inclusion('r, lft_of_type::<A>()) == true &*& 0 <= v.len &*&
        INTERNAL_PRE
{
    open <indexed::Vec<'r, T, A>>.own(t, v);
    open Vec(t, v, ?id, ?p, ?cap, ?n);
    close Vec(t, v, id, p, cap, n);
}

lem success<'r, T, A>(t: thread_id_t, x: *Vec<'r, T, A>, value: T, replacement: T,
                       v: Vec<'r, T, A>, id: std::alloc::alloc_id_t, p: *T, cap: usize,
                       n: usize, xs: list<T>, spare: list<option<T>>, out: Answer<T>)
    req lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
        INTERNAL_POST
    ens thread_token(t) &*& *x |-> ?after &*& <indexed::Vec<'r, T, A>>.own(t, after) &*&
        <indexed_client::Answer<T>>.own(t, out) &*&
        out == answer(value, replacement);
{
    close <std::option::Option<T>>.own(t, out.pair.popped);
    close <returned::Returned<T, std::option::Option<T>>>.own(t, out.pair);
    close <indexed_client::Answer<T>>.own(t, out);
    close <indexed::Vec<'r, T, A>>.own(t, w);
}

lem failure<'r, T, A>(t: thread_id_t, x: *Vec<'r, T, A>, replacement: T,
                       v: Vec<'r, T, A>, id: std::alloc::alloc_id_t, p: *T, cap: usize,
                       n: usize, xs: list<T>, spare: list<option<T>>)
    req lifetime_inclusion('r, lft_of_type::<A>()) == true &*& v.len == n &*& 0 <= n &*&
        INTERNAL_UNWIND
    ens thread_token(t) &*& *x |-> ?after &*& <indexed::Vec<'r, T, A>>.own(t, after);
{
    close indexed::failed::<'r, T, A>(t, x, v, id, p, cap, n, xs, spare, replacement);
    indexed::recover::<'r, T, A>(t, x);
    assert *x |-> ?last;
    close <indexed::Vec<'r, T, A>>.own(t, last);
}
@*/

pub fn through<'a, 'r, T, A: Allocator>(x: &'a mut Vec<'r, T, A>, value: T, replacement: T)
    -> Answer<T>
// FUNCTIONAL
/*@
safety_proof {
    let t = _t;
    let receiver = Vec_full_borrow_content::<'r, T, A>(t, x);
    open_full_borrow(_q_a, 'a, receiver);
    open Vec_full_borrow_content::<'r, T, A>(t, x)();
    open_points_to(&(*x).buf);
    close_points_to(x);
    enter::<'r, T, A>(t, x, value, replacement);
    assert *x |-> ?init;
    assert Vec(t, init, ?aid0, ?p0, ?cap0, ?n0);
    assert array_at_lft(aid0.lft, p0, n0, ?xs0);
    assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0, ?spare0);
    let outcome = call();
    match outcome {
        returning(pair) => {
            success::<'r, T, A>(t, x, value, replacement, init, aid0, p0, cap0, n0, xs0, spare0, pair);
        }
        unwinding => {
            failure::<'r, T, A>(t, x, replacement, init, aid0, p0, cap0, n0, xs0, spare0);
        }
    }
    open_points_to(x);
    close_points_to(&(*x).buf);
    close Vec_full_borrow_content::<'r, T, A>(t, x)();
    close_full_borrow(receiver);
    leak full_borrow('a, receiver);
}
@*/
{
    Answer { pair: round_trip/*@::<T, A, 'a, 'r>@*/(x, value, replacement) }
}
