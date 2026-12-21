// Transfer an owned vector into uninitialized destination storage.
unsafe fn after_move<T0, T1, A: Allocator>(
    v: Vec<T0, A>, x: *mut Vec<T1, A>, inputs: Returned<T1, T1>,
) -> Returned<T1, Option<T1>>
/*@
req thread_token(currentThread) &*& *x |-?-> none &*&
    Vec::<T0, A>(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _) &*&
    std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
    (n == 0 || std::mem::size_of::<T0>() == 0 && is_subtype_of::<T0, T1>()) == true &*&
    std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
    (n == 0 || inputs.original == upcast::<T0, T1>(head(xs))) == true &*&
    <T1>.own(currentThread, inputs.original) &*& <T1>.own(currentThread, inputs.popped);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.len == n &*& w.buf.inner == v.buf.inner &*&
    (std::mem::size_of::<T1>() != 0 || cap == usize::MAX) == true &*&
    Vec(currentThread, w, id, p as *T1, cap, n) &*&
    array_at_lft(id.lft, p as *T1, n, vec::convert_elements::<T0, T1>(xs)) &*&
    foreach(vec::convert_elements::<T0, T1>(xs), own(currentThread)) &*&
    array_at_lft_(id.lft, (p as *T1) + n, cap - n, ?spare) &*&
    (n == cap || head(spare) == some(inputs.popped)) == true &*&
    <T1>.own(currentThread, inputs.original) &*& <T1>.own(currentThread, inputs.popped) &*&
    result.original == inputs.original &*& result.popped == Option::Some(inputs.popped);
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
        header == x &*& length == v.len &*& before.len == n &*& before.buf.inner == v.buf.inner &*&
        len == n &*& prefix == vec::convert_elements::<T0, T1>(xs)
    } else {
        h == 1/2 &*& n < cap &*& len == n + 1 &*& prefix == append(vec::convert_elements::<T0, T1>(xs), [inputs.popped]) &*&
        ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
        [1/2](*x |-> ?shorter) &*& shorter.len == n &*& shorter.buf.inner == v.buf.inner &*&
        length == n &*& before.buf.inner == v.buf.inner
    };
@*/
{
    // Retire the source and both arguments together before any raw
    // read. Each field is moved once. No path drops the old storage.
    let mut retired = core::mem::ManuallyDrop::new(Returned { original: v, popped: inputs });
    let all = &mut *retired;
    let pair = &mut all.popped;
    //@ close_points_to(&(*all).original);
    let sample = &raw mut pair.original;
    //@ produce_type_interp::<T0>();
    //@ produce_type_interp::<T1>();
    //@ vec::Vec_inv2();
    //@ vec::move_storage::<T0, T1>(sample, currentThread, id, p, cap, n);
    //@ leak type_interp::<T0>();
    //@ leak type_interp::<T1>();
    //@ close_points_to(pair);
    // Establish writable destination storage before taking ownership
    // of the new header. Install it before the call that can unwind.
    //@ open_points_to_(x);
    let target = unsafe { crate::vec::take_header::<T0, T1, A>(&mut all.original) };
    unsafe { core::ptr::write(x, target) };
    //@ close_points_to(x);
    //@ open_points_to(&(*all).original);
    let args = unsafe { core::ptr::read(pair) };
    unsafe { vf_round_trip(&mut *x, args.original, args.popped) }
}
