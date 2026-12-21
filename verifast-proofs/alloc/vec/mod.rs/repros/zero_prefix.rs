/*@
lem observe_value<T>(p: *T)
    req std::mem::size_of::<T>() == 0 &*& *p |-> ?v;
    ens *p |-> v &*& of_u8s_::<T>(nil) == some(v);
{
    to_u8s_(p);
    open array_(p as *u8, 0, ?bytes);
    assert bytes == nil;
    assert of_u8s_::<T>(nil) == some(v);
    close array_(p as *u8, 0, nil);
    from_u8s_(p);
}

fix vec_fields<T0, T1, A0, A1>(v: Vec<T0, A0>) -> Vec<T1, A1> {
    Vec::<T1, A1> {
        buf: raw_vec::RawVec::<T1, A1> { inner: raw_vec::inner_fields::<A0, A1>(v.buf.inner) },
        len: v.len
    }
}

lem observe_source<T>(k: lifetime_t, p: *T)
    req std::mem::size_of::<T>() == 0 &*& array_at_lft(k, p, ?n, ?xs) &*& 0 < n;
    ens array_at_lft(k, p, n, xs) &*& of_u8s_::<T>(nil) == some(head(xs));
{
    open array_at_lft(k, p, n, xs);
    open points_to_at_lft(k, p, ?first);
    to_u8s__at_lft(p);
    open array_at_lft_(k, p as *u8, 0, ?bytes);
    assert bytes == nil;
    assert of_u8s_::<T>(nil) == some(first);
    close array_at_lft_(k, p as *u8, 0, nil);
    from_u8s__at_lft(p);
    close points_to_at_lft(k, p, first);
    close array_at_lft(k, p, n, xs);
}

// With an empty prefix the whole buffer is spare. Equal layouts suffice
// even for nonzero strides and unrelated element types.
lem move_storage<T0, T1>(sample: *T1, t: thread_id_t, id: alloc_id_t, p: *T0, cap: usize, n: usize)
    req type_interp::<T0>() &*& type_interp::<T1>() &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        (n == 0 || std::mem::size_of::<T0>() == 0 && is_subtype_of::<T0, T1>()) == true &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*&
        *sample |-> ?input &*& (n == 0 || input == upcast::<T0, T1>(head(xs))) == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& *sample |-> input &*&
        array_at_lft(id.lft, p as *T1, n, convert_elements::<T0, T1>(xs)) &*&
        foreach(convert_elements::<T0, T1>(xs), own(t)) &*&
        array_at_lft_(id.lft, (p as *T1) + n, cap - n, _);
{
    if n == 0 {
        open array_at_lft(id.lft, p, n, xs);
        close array_at_lft(id.lft, p as *T1, 0, nil);
        open foreach(xs, own(t));
        close foreach(convert_elements::<T0, T1>(xs), own(t));
    } else {
        observe_source(id.lft, p);
        observe_value(sample);
        produce_lem_ptr_chunk decode_as<T0, T1>(t)(bs, x) {
            open decoder_input::<T0, T1>(t, bs, x);
            match bs { nil => {} cons(b, tail_) => {} }
            assert bs == nil;
            assert x == head(xs);
            assert of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x));
            close decoder_output::<T0, T1>(t, bs, x);
        } {
            move_prefix::<T0, T1>(id.lft, p, n, xs, t);
        }
        move_owners::<T0, T1>(t, xs);
    }
    raw_vec::move_spare::<T0, T1>(id.lft, p + n, cap - n);
}

lem move_zero<T0, T1, A0, A1>(sample: *T1, w: Vec<T1, A1>)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == 0 &*& std::mem::size_of::<T1>() == 0 &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        Vec::<T0, A0>(?t, ?v, ?id, ?p, ?cap, ?n) &*&
        w.len == v.len &*& raw_vec::same_buffer(v.buf.inner, w.buf.inner, 0) == true &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*&
        *sample |-> ?value &*& (n == 0 || value == upcast::<T0, T1>(head(xs))) == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& *sample |-> value &*&
        Vec::<T1, A1>(t, w, id, p as *T1, cap, n) &*&
        array_at_lft(id.lft, p as *T1, n, convert_elements::<T0, T1>(xs)) &*&
        foreach(convert_elements::<T0, T1>(xs), own(t)) &*&
        array_at_lft_(id.lft, (p as *T1) + n, cap - n, _) &*& cap == usize::MAX;
{
    Vec_inv2();
    open Vec(t, v, id, p, cap, n);
    raw_vec::move_buffer::<T0, T1, A0, A1>(w.buf);
    close Vec(t, w, id, p as *T1, cap, n);
    move_storage::<T0, T1>(sample, t, id, p, cap, n);
}

// Compare to the decoded source value without exposing the existential
// element list of Vec_resources. A nonempty source proves the some case.
fix agrees<T0, T1>(decoded: option<T0>, value: T1) -> bool {
    match decoded {
        none => true,
        some(x) => value == upcast::<T0, T1>(x)
    }
}

// Use the required whole-buffer and length terms. These two observations
// of their behavior remain hypotheses, even for zero-sized elements.
lem move_zero_ownership<T0, T1, A0, A1>(sample: *T1)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec::Vec_resources::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == 0 &*& std::mem::size_of::<T1>() == 0 &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        upcast::<usize, usize>(v.len) == v.len &*&
        raw_vec::same_buffer(v.buf.inner,
            upcast::<raw_vec::RawVec<T0, A0>, raw_vec::RawVec<T1, A1>>(v.buf).inner, 0) == true &*&
        *sample |-> ?value &*& (v.len == 0 || agrees::<T0, T1>(of_u8s_::<T0>(nil), value)) == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec::Vec_resources::<T1, A1>(t, vec::Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) }) &*&
        *sample |-> value;
{
    open Vec_resources::<T0, A0>(t, v);
    assert Vec(t, v, ?id, ?p, ?cap, ?n);
    open Vec(t, v, id, p, cap, n);
    close Vec(t, v, id, p, cap, n);
    if n != 0 {
        observe_source(id.lft, p);
    }
    let w = Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) };
    move_zero::<T0, T1, A0, A1>(sample, w);
    close Vec_resources::<T1, A1>(t, w);
}
@*/
