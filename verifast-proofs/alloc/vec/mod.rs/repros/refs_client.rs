// On a mismatch the source is returned and x remains uninitialized.
pub struct Attempt<S, R, P> {
    pub source: S,
    pub original: R,
    pub popped: P,
}

// Rust shortens the header by value. Update all reference slots before using the vector.
unsafe fn after_refs<'a, 'b: 'a, T, A: Allocator>(
    v: Vec<&'b mut T, A>, x: *mut Vec<&'a mut T, A>, value: &'a mut T, replacement: &'a mut T,
) -> Attempt<Option<Vec<&'b mut T, A>>, &'a mut T, Option<&'a mut T>>
/*@
req thread_token(currentThread) &*& *x |-?-> none &*&
    Vec::<&'b mut T, A>(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, vec::exclusive::<'b, T>(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?old_spare) &*&
    lifetime_inclusion('a, 'b) == true &*&
    <&'a mut T>.own(currentThread, value) &*& <&'a mut T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*&
    <&'a mut T>.own(currentThread, value) &*& <&'a mut T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement) &*&
    if std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &&
       std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>() {
        result.source == Option::None &*&
        *x |-> ?w &*& w.len == n &*& w.buf.inner == v.buf.inner &*&
        Vec(currentThread, w, id, p as * &'a mut T, cap, n) &*&
        array_at_lft(id.lft, p as * &'a mut T, n, vec::shorter_refs::<'a, 'b, T>(xs)) &*&
        foreach(vec::shorter_refs::<'a, 'b, T>(xs), own(currentThread)) &*&
        array_at_lft_(id.lft, (p as * &'a mut T) + n, cap - n, ?spare) &*&
        (n == cap || head(spare) == some(replacement)) == true
    } else {
        result.source == Option::Some(v) &*& *x |-?-> none &*&
        Vec::<&'b mut T, A>(currentThread, v, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, vec::exclusive::<'b, T>(currentThread)) &*&
        array_at_lft_(id.lft, p + n, cap - n, old_spare)
    };
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    Vec(currentThread, ?before, id, (p as * &'a mut T), cap, ?len) &*&
    array_at_lft(id.lft, (p as * &'a mut T), len, ?prefix) &*& foreach(prefix, own(currentThread)) &*&
    array_at_lft_(id.lft, (p as * &'a mut T) + len, cap - len, ?rest) &*&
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
        len == n &*& prefix == vec::shorter_refs::<'a, 'b, T>(xs)
    } else {
        h == 1/2 &*& n < cap &*& len == n + 1 &*& prefix == append(vec::shorter_refs::<'a, 'b, T>(xs), [replacement]) &*&
        ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
        [1/2](*x |-> ?shorter) &*& shorter.len == n &*& shorter.buf.inner == v.buf.inner &*&
        length == n &*& before.buf.inner == v.buf.inner
    };
@*/
{
    // Retire the only source before the raw move. Let rustc check the
    // lifetime change on the value read with the original element type.
    let mut retired = core::mem::ManuallyDrop::new(v);
    let source = &mut *retired;
    let compatible = refs_match::<'a, 'b, T>/*@::<'a, 'b, T>@*/();
    // Expose the destination fields before the raw read so no pending
    // Vec is live across this proof step.
    //@ if compatible { open_points_to_(x); }
    let old = unsafe { core::ptr::read::<Vec<&'b mut T, A>>(source) };
    if !compatible {
        return Attempt { source: Some(old), original: value, popped: Some(replacement) };
    }
    let short: Vec<&'a mut T, A> = old;
    unsafe { core::ptr::write(x, short) };
    //@ close_points_to(x);
    unsafe { crate::vec::shift/*@::<'a, 'b, T, A>@*/(x) };
    let pair = unsafe { vf_round_trip(&mut *x, value, replacement) };
    Attempt { source: None, original: pair.original, popped: pair.popped }
}
