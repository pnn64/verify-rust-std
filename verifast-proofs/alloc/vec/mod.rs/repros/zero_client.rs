unsafe fn prepare_zero<T0, T1, A0: Allocator, A1: Allocator>(
    mut value: T1, replacement: T1,
) -> Returned<T1, T1>
/*@
req Vec::<T0, A0>(currentThread, ?v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _) &*&
    is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
    std::mem::size_of::<T0>() == 0 &*& std::mem::size_of::<T1>() == 0 &*&
    std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
    (n == 0 || value == upcast::<T0, T1>(head(xs))) == true &*&
    <T1>.own(currentThread, value) &*& <T1>.own(currentThread, replacement);
@*/
/*@
ens Vec::<T1, A1>(currentThread, vec::vec_fields::<T0, T1, A0, A1>(v), id, p as *T1, cap, n) &*&
    cap == usize::MAX &*& v.len == n &*&
    array_at_lft(id.lft, p as *T1, n, vec::convert_elements::<T0, T1>(xs)) &*&
    foreach(vec::convert_elements::<T0, T1>(xs), own(currentThread)) &*&
    array_at_lft_(id.lft, (p as *T1) + n, cap - n, _) &*&
    <T1>.own(currentThread, value) &*& <T1>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == replacement;
@*/
//@ on_unwind_ens false;
{
    let sample = &raw mut value;
    //@ produce_type_interp::<T0>();
    //@ produce_type_interp::<T1>();
    //@ let start = vec::vec_fields::<T0, T1, A0, A1>(v);
    //@ raw_vec::observe_inner::<A0, A1>(v.buf.inner, 0);
    //@ vec::move_zero::<T0, T1, A0, A1>(sample, start);
    //@ leak type_interp::<T0>();
    //@ leak type_interp::<T1>();
    //@ open Vec(currentThread, start, id, p as *T1, cap, n);
    //@ close Vec(currentThread, start, id, p as *T1, cap, n);
    Returned { original: value, popped: replacement }
}

// The caller supplies an already converted header. All buffer resources
// still describe the source vector, including the original prefix.
unsafe fn after_zero<T0, T1, A0: Allocator, A1: Allocator>(
    x: &mut Vec<T1, A1>, value: T1, replacement: T1,
) -> Returned<T1, Option<T1>>
/*@
req thread_token(currentThread) &*& *x |-> ?start &*&
    Vec::<T0, A0>(currentThread, ?v, ?id, ?p, ?cap, ?n) &*&
    start == vec::vec_fields::<T0, T1, A0, A1>(v) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _) &*&
    is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*&
    std::mem::size_of::<T0>() == 0 &*& std::mem::size_of::<T1>() == 0 &*&
    std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
    (n == 0 || value == upcast::<T0, T1>(head(xs))) == true &*&
    <T1>.own(currentThread, value) &*& <T1>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.len == n &*& w.buf == start.buf &*&
    cap == usize::MAX &*& Vec(currentThread, w, id, p as *T1, cap, n) &*&
    array_at_lft(id.lft, p as *T1, n, vec::convert_elements::<T0, T1>(xs)) &*&
    foreach(vec::convert_elements::<T0, T1>(xs), own(currentThread)) &*&
    array_at_lft_(id.lft, (p as *T1) + n, cap - n, ?spare) &*&
    (n == cap || head(spare) == some(replacement)) == true &*&
    <T1>.own(currentThread, value) &*& <T1>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    Vec(currentThread, ?before, id, (p as *T1), cap, ?len) &*&
    array_at_lft(id.lft, (p as *T1), len, ?prefix) &*& foreach(prefix, own(currentThread)) &*&
    array_at_lft_(id.lft, (p as *T1) + len, cap - len, ?rest) &*&
    [?h]vec::struct_Vec_padding(?header) &*& [h](*header).len |-> ?length &*&
    ref_readonly_end_token(?vec_r, &(*header).buf, h/2) &*& ref_initialized(vec_r) &*&
    [h/2](*(&(*header).buf) |-> before.buf) &*&
    [h/2]raw_vec::struct_RawVec_padding(vec_r) &*&
    ref_readonly_end_token(?raw_r, &(*vec_r).inner, h/4) &*& ref_initialized(raw_r) &*&
    [h/4](*(&(*vec_r).inner) |-> before.buf.inner) &*&
    ref_readonly_end_token(?inner_r, raw_r, h/8) &*& ref_initialized(inner_r) &*&
    [h/8](*raw_r |-> before.buf.inner) &*& [h/8](*inner_r |-> before.buf.inner) &*&
    if h == 1 {
        header == x &*& length == start.len &*& before == start &*& len == n &*& prefix == vec::convert_elements::<T0, T1>(xs)
    } else {
        h == 1/2 &*& n < cap &*& len == n + 1 &*& prefix == append(vec::convert_elements::<T0, T1>(xs), [replacement]) &*&
        ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
        [1/2](*x |-> ?shorter) &*& shorter.len == n &*& shorter.buf == start.buf &*&
        length == n &*& before.buf == start.buf
    };
@*/
{
    let inputs = unsafe { prepare_zero::<T0, T1, A0, A1>(value, replacement) };
    unsafe { vf_round_trip(x, inputs.original, inputs.popped) }
}
