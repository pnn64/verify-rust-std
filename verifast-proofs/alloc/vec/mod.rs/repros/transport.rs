// Appended to the covariant vec module by transport.sh.
// The driver checks this predicate against the actual Vec.own body.
/*@
pred Vec_resources<T, A>(t: thread_id_t, v: Vec<T, A>) =
    Vec(t, v, ?alloc_id, ?ptr, ?capacity, ?len) &*&
    array_at_lft(alloc_id.lft, ptr, len, ?elems) &*& foreach(elems, own(t)) &*&
    array_at_lft_(alloc_id.lft, ptr + len, capacity - len, _);

// Rebuild just the allocator parameter by value. The other fields keep
// their values. The front end's generated upcast uses a different term.
fix rebind_allocator<T, A0, A1>(v: Vec<T, A0>) -> Vec<T, A1> {
    Vec::<T, A1> {
        buf: raw_vec::RawVec::<T, A1> {
            inner: raw_vec::RawVecInner::<A1> {
                ptr: v.buf.inner.ptr, cap: v.buf.inner.cap,
                alloc: upcast::<A0, A1>(v.buf.inner.alloc)
            }
        },
        len: v.len
    }
}

lem move_allocator<T, A0, A1>()
    req is_subtype_of::<A0, A1>() == true &*& Vec::<T, A0>(?t, ?v, ?id, ?p, ?cap, ?n);
    ens Vec::<T, A1>(t, rebind_allocator::<T, A0, A1>(v), id, p, cap, n);
{
    open Vec(t, v, id, p, cap, n);
    let w = rebind_allocator::<T, A0, A1>(v);
    raw_vec::move_buffer::<T, T, A0, A1>(w.buf);
    close Vec(t, w, id, p, cap, n);
}

lem move_allocator_ownership<T, A0, A1>()
    req is_subtype_of::<A0, A1>() == true &*& Vec_resources::<T, A0>(?t, ?v);
    ens Vec_resources::<T, A1>(t, rebind_allocator::<T, A0, A1>(v));
{
    open Vec_resources::<T, A0>(t, v);
    move_allocator::<T, A0, A1>();
    close Vec_resources::<T, A1>(t, rebind_allocator::<T, A0, A1>(v));
}
@*/

/*@
fix convert_elements<T0, T1>(xs: list<T0>) -> list<T1> {
    match xs {
        nil => nil,
        cons(x, rest) => cons(upcast::<T0, T1>(x), convert_elements::<T0, T1>(rest))
    }
}

// Element ownership uses the existing subtype rule independently of memory.
lem move_owners<T0, T1>(t: thread_id_t, xs: list<T0>)
    req foreach(xs, own(t)) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& foreach(convert_elements::<T0, T1>(xs), own(t));
{
    open foreach(xs, own(t));
    match xs {
        nil => {}
        cons(x, rest) => {
            open own::<T0>(t)(x);
            own_mono::<T0, T1>(t, x);
            close own::<T1>(t)(upcast::<T0, T1>(x));
            move_owners::<T0, T1>(t, rest);
        }
    }
    close foreach(convert_elements::<T0, T1>(xs), own(t));
}

// Keep the type-dependent expressions in ordinary predicates. In 26.10
// a locally constructed lemma pointer cannot directly evaluate them
// in the function type precondition. Both predicates are opened below
// or in the caller's proof of decode_as.
pred decoder_input<T0, T1>(t: thread_id_t, bs: list<option<u8>>, x: T0) =
    type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
    std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
    std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
    length(bs) == std::mem::size_of::<T0>() &*& of_u8s_::<T0>(bs) == some(x) &*& <T0>.own(t, x);

pred decoder_output<T0, T1>(t: thread_id_t, bs: list<option<u8>>, x: T0) =
    type_interp::<T0>() &*& type_interp::<T1>() &*& <T0>.own(t, x) &*&
    of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x));

lem_type decode_as<T0, T1>(t: thread_id_t) = lem(bs: list<option<u8>>, x: T0);
    req decoder_input::<T0, T1>(t, bs, x);
    ens decoder_output::<T0, T1>(t, bs, x);

lem move_prefix<T0, T1>(k: lifetime_t, p: *T0, n: usize, xs: list<T0>, t: thread_id_t)
    req array_at_lft(k, p, n, xs) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        foreach(xs, own(t)) &*& is_decode_as::<T0, T1>(?convert, t);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& is_decode_as::<T0, T1>(convert, t) &*&
        array_at_lft(k, p as *T1, n, convert_elements::<T0, T1>(xs)) &*& foreach(xs, own(t));
{
    open array_at_lft(k, p, n, xs);
    match xs {
        nil => {}
        cons(x, tail_) => {
            open foreach(xs, own(t));
            open own::<T0>(t)(x);
            open points_to_at_lft(k, p, x);
            to_u8s__at_lft::<T0>(p);
            assert array_at_lft_(k, p as *u8, _, ?bs);
            close decoder_input::<T0, T1>(t, bs, x);
            convert(bs, x);
            open decoder_output::<T0, T1>(t, bs, x);
            from_u8s__at_lft::<T1>(p as *T1);
            close points_to_at_lft(k, p as *T1, upcast::<T0, T1>(x));
            close own::<T0>(t)(x);
            move_prefix::<T0, T1>(k, p + 1, n - 1, tail_, t);
            close foreach(xs, own(t));
        }
    }
    close array_at_lft(k, p as *T1, n, convert_elements::<T0, T1>(xs));
}

// No decoder is needed for an empty prefix or for any spare slot.
pred prefix_decoder<T0, T1>(t: thread_id_t, n: usize) =
    if n == 0 { true } else { is_decode_as::<T0, T1>(_, t) };

lem move_vec<T0, T1, A0, A1>(w: Vec<T1, A1>)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        Vec::<T0, A0>(?t, ?v, ?id, ?p, ?cap, ?n) &*&
        w.len == v.len &*& raw_vec::same_buffer(v.buf.inner, w.buf.inner, std::mem::size_of::<T0>()) == true &*&
        prefix_decoder::<T0, T1>(t, v.len) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& prefix_decoder::<T0, T1>(t, v.len) &*&
        Vec::<T1, A1>(t, w, id, p as *T1, cap, n) &*&
        array_at_lft(id.lft, p as *T1, n, convert_elements::<T0, T1>(xs)) &*&
        foreach(convert_elements::<T0, T1>(xs), own(t)) &*&
        array_at_lft_(id.lft, (p as *T1) + n, cap - n, _);
{
    open Vec(t, v, id, p, cap, n);
    raw_vec::move_buffer::<T0, T1, A0, A1>(w.buf);
    close Vec(t, w, id, p as *T1, cap, n);
    open prefix_decoder::<T0, T1>(t, v.len);
    if n == 0 {
        open array_at_lft(id.lft, p, n, xs);
        close array_at_lft(id.lft, p as *T1, 0, nil);
    } else {
        move_prefix::<T0, T1>(id.lft, p, n, xs, t);
    }
    close prefix_decoder::<T0, T1>(t, v.len);
    move_owners::<T0, T1>(t, xs);
    raw_vec::move_spare::<T0, T1>(id.lft, p + n, cap - n);
}

// The result uses the two upcasts in the required Vec_own_mono.
lem move_vec_ownership<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec::Vec_resources::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
        upcast::<usize, usize>(v.len) == v.len &*&
        raw_vec::same_buffer(v.buf.inner,
            upcast::<raw_vec::RawVec<T0, A0>, raw_vec::RawVec<T1, A1>>(v.buf).inner,
            std::mem::size_of::<T0>()) == true &*&
        prefix_decoder::<T0, T1>(t, v.len);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        vec::Vec_resources::<T1, A1>(t, vec::Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) }) &*&
        prefix_decoder::<T0, T1>(t, v.len);
{
    open Vec_resources::<T0, A0>(t, v);
    let w = Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) };
    move_vec::<T0, T1, A0, A1>(w);
    close Vec_resources::<T1, A1>(t, w);
}
@*/
