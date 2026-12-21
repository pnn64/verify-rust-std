/*@
// These obligations are for the inlined MIR, in addition to the proofs
// of the Rust bodies. In particular neither compiler assumption in pop
// is an input. Both must follow from the vector held at entry.
lem inlined_limits<T, A>(t: thread_id_t, v: Vec<T, A>)
    req Vec(t, v, ?id, ?p, ?cap, ?n) &*& array_at_lft(id.lft, p, n, ?xs);
    ens Vec(t, v, id, p, cap, n) &*& array_at_lft(id.lft, p, n, xs) &*& v.len == n &*&
        cap == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { v.buf.inner.cap.as_inner() }) &*&
        0 <= n &*& n <= cap &*& cap <= usize::MAX &*&
        (n == 0 || (0 <= n - 1 && n - 1 < cap && n - 1 <= std::mem::MAX_SLICE_LEN::<T>())) == true &*&
        (n == cap || (n < cap && n + 1 <= usize::MAX && n + 1 <= cap)) == true;
{
    Vec_inv();
    open Vec(t, v, id, p, cap, n);
    open raw_vec::RawVec(t, v.buf, id, p, cap);
    open raw_vec::RawVecInner(t, v.buf.inner, _, _, _, _);
    if std::mem::size_of::<T>() == 0 {
        assert cap == usize::MAX;
    } else {
        assert cap == v.buf.inner.cap.as_inner();
    }
    if n != 0 {
        assert n - 1 >= 0;
        assert n - 1 < cap;
        assert n - 1 <= std::mem::MAX_SLICE_LEN::<T>();
        // Avoid splitting two arrays with the same base at zero offset.
        if n == 1 || std::mem::size_of::<T>() == 0 {
            assert p + (n - 1) == p;
        } else {
            array_at_lft_split(p, n - 1);
            assert pointer_within_limits(p + (n - 1)) == true;
            array_at_lft_join(p);
        }
        assert pointer_within_limits(p + (n - 1)) == true;
        assert (n - 1) * std::mem::size_of::<T>() <= isize::MAX;
    }
    if n != cap {
        assert n < cap;
        assert n + 1 <= usize::MAX;
        assert n + 1 <= cap;
        assert pointer_within_limits(p + n) == true;
        assert n * std::mem::size_of::<T>() <= isize::MAX;
    }
    close raw_vec::RawVecInner(t, v.buf.inner, Layout::new::<T>(), id, p as *u8, cap);
    close raw_vec::RawVec(t, v.buf, id, p, cap);
    close Vec(t, v, id, p, cap, n);
}
@*/
