// Appended to the covariant vec module by frame.sh.
/*@
lem move_header<U, V, A>(t: thread_id_t, src: Vec<U, A>, dst: Vec<V, A>)
    req Vec(t, src, ?id, ?p, ?cap, ?n) &*& src.len == dst.len &*& src.buf.inner == dst.buf.inner &*&
        std::mem::size_of::<U>() == std::mem::size_of::<V>() &*&
        std::mem::align_of::<U>() == std::mem::align_of::<V>();
    ens Vec(t, dst, id, p as *V, cap, n) &*& dst.len == n;
{
    open Vec(t, src, id, p, cap, n);
    open raw_vec::RawVec(t, src.buf, id, p, cap);
    open raw_vec::RawVecInner(t, src.buf.inner, _, _, _, _);
    close raw_vec::RawVecInner(t, dst.buf.inner, Layout::new::<V>(), id, p as *u8, cap);
    close raw_vec::RawVec(t, dst.buf, id, p as *V, cap);
    close Vec(t, dst, id, p as *V, cap, n);
}

fix width(n: usize, cap: usize) -> usize { if n == cap { 0 } else { 1 } }

lem prepare_slot<U, V>(k: lifetime_t, p: *U, n: usize, cap: usize)
    req 0 <= n &*& n <= cap &*& array_at_lft_(k, p + n, cap - n, ?ss) &*&
        std::mem::size_of::<U>() == std::mem::size_of::<V>() &*&
        std::mem::align_of::<U>() == std::mem::align_of::<V>();
    ens array_at_lft_(k, (p as *V) + n, width(n, cap), _) &*&
        array_at_lft_(k, (p + n) + width(n, cap), cap - n - width(n, cap), drop(width(n, cap), ss));
{
    array_at_lft__split(p + n, width(n, cap));
    raw_vec::move_spare::<U, V>(k, p + n, width(n, cap));
}

lem return_slot<U, V>(k: lifetime_t, p: *U, n: usize, cap: usize)
    req 0 <= n &*& n <= cap &*&
        array_at_lft_(k, (p as *V) + n, width(n, cap), _) &*&
        array_at_lft_(k, (p + n) + width(n, cap), cap - n - width(n, cap), ?tail_) &*&
        std::mem::size_of::<U>() == std::mem::size_of::<V>() &*&
        std::mem::align_of::<U>() == std::mem::align_of::<V>();
    ens array_at_lft_(k, p + n, cap - n, ?ss) &*& drop(width(n, cap), ss) == tail_;
{
    raw_vec::move_spare::<V, U>(k, (p as *V) + n, width(n, cap));
    assert array_at_lft_(k, p + n, width(n, cap), ?front);
    array_at_lft__join(p + n);
    match front {
        nil => {}
        cons(x, rest) => { match rest { nil => {} cons(y, more) => {} } }
    }
}
@*/
