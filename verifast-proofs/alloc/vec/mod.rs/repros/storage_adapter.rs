// Apply the three functional clauses of the checked round trip to a
// caller with ordinary storage. The driver inserts the clauses verbatim
// apart from binding the thread, initial header and result.
/*@
lem enter<T, A>(t: thread_id_t, x: *Vec<T, A>, value: T, replacement: T)
    nonghost_callers_only
    req [1/2]lifetime_token(?k) &*& lifetime_inclusion(k, lft_of_type::<A>()) == true &*&
        thread_token(t) &*& *x |-> ?v &*& vec::ordinary(t, v) &*&
        <T>.own(t, value) &*& <T>.own(t, replacement);
    ens INTERNAL_PRE &*&
        vec::suspended(k, id.lft, p, cap) &*& 0 <= n &*& n <= cap;
{
    open vec::ordinary(t, v);
    assert Vec(t, v, ?id, ?p, ?cap, ?n);
    vec::Vec_inv();
    open Vec(t, v, id, p, cap, n);
    close Vec(t, v, id, p, cap, n);
    lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
    vec::activate(k, id.lft, p, n, cap);
}

lem success<T, A>(t: thread_id_t, x: *Vec<T, A>, value: T, replacement: T,
                  v: Vec<T, A>, id: std::alloc::alloc_id_t, p: *T, cap: usize,
                  n: usize, xs: list<T>, spare: list<option<T>>, k: lifetime_t, out: Answer<T>)
    nonghost_callers_only
    req vec::suspended(k, id.lft, p, cap) &*& 0 <= n &*& n <= cap &*& v.len == n &*&
        INTERNAL_POST
    ens [1/2]lifetime_token(k) &*& thread_token(t) &*& *x |-> ?after &*& vec::ordinary(t, after) &*&
        <round_trip::Answer<T>>.own(t, out) &*& out == answer(value, replacement);
{
    vec::release(k, id.lft, p, n, cap);
    assert array_at_lft(id.lft, p, n, xs);
    assert array_at_lft_(id.lft, p + n, cap - n,
                         if n == cap { spare } else { cons(some(replacement), tail(spare)) });
    close vec::ordinary(t, w);
    close <std::option::Option<T>>.own(t, out.pair.popped);
    close <returned::Returned<T, std::option::Option<T>>>.own(t, out.pair);
    close <round_trip::Answer<T>>.own(t, out);
}

lem failure<T, A>(t: thread_id_t, x: *Vec<T, A>, replacement: T,
                  v: Vec<T, A>, id: std::alloc::alloc_id_t, p: *T, cap: usize,
                  n: usize, xs: list<T>, spare: list<option<T>>, k: lifetime_t)
    nonghost_callers_only
    req vec::suspended(k, id.lft, p, cap) &*& 0 <= n &*& n <= cap &*& v.len == n &*&
        INTERNAL_UNWIND
    ens [1/2]lifetime_token(k) &*& thread_token(t) &*& *x |-> ?after &*& vec::ordinary(t, after);
{
    if h == 1 {
        vec::restore_header(x, 1, before);
    } else {
        assert [1/2](*x |-> ?shorter);
        vec::restore_header(header, 1/2, shorter);
        end_ref_readonly(header);
        assert *x |-> ?next;
        vec::Vec_inv();
        vec::retire_last(t, p, len, cap);
        open Vec(t, before, id, p, cap, len);
        close Vec(t, next, id, p, cap, n);
        take_prefix(xs, [replacement]);
        nth_append_r(xs, [replacement], 0);
    }
    assert *x |-> ?last;
    vec::release(k, id.lft, p, n, cap);
    assert array_at_lft(id.lft, p, n, xs);
    assert array_at_lft_(id.lft, p + n, cap - n,
                         if h == 1 { spare } else { cons(some(replacement), tail(spare)) });
    close vec::ordinary(t, last);
}
@*/

// The wrapper lets the external specification refer to Answer without
// relying on Option being available while parsing that specification.
pub fn through<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T) -> Answer<T>
// FUNCTIONAL
// SAFETY
{
    Answer { pair: round_trip(x, value, replacement) }
}
