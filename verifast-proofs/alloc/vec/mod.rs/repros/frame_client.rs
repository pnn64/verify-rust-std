// The caller provides a scratch header. It is raw storage on return.
// All initialized slots stay with the owner, at their original type.
unsafe fn via_frame<'a, 'b: 'a, T, A: Allocator>(
    owner: &mut Vec<&'b mut T, A>, x: *mut Vec<&'a mut T, A>,
    value: &'a mut T, replacement: &'a mut T,
) -> Returned<&'a mut T, Option<&'a mut T>>
/*@
req thread_token(currentThread) &*& *owner |-> ?v &*& *x |-?-> none &*&
    Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?ss) &*&
    <&'a mut T>.own(currentThread, value) &*& <&'a mut T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *owner |-> v &*& *x |-?-> _ &*&
    Vec(currentThread, v, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?after) &*&
    drop(vec::width(n, cap), after) == drop(vec::width(n, cap), ss) &*&
    <&'a mut T>.own(currentThread, value) &*& <&'a mut T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& *owner |-> v &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, (p + n) + vec::width(n, cap), cap - n - vec::width(n, cap),
                  drop(vec::width(n, cap), ss)) &*&
    v.len == n &*& 0 <= n &*& n <= cap &*&
    std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &*&
    std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>() &*&
    Vec(currentThread, ?before, id, p as * &'a mut T, cap, ?len) &*& before.buf.inner == v.buf.inner &*&
    [?h]vec::struct_Vec_padding(?header) &*& [h](*header).len |-> ?length &*&
    ref_readonly_end_token(?vec_r, &(*header).buf, h/2) &*& ref_initialized(vec_r) &*&
    [h/2](*(&(*header).buf) |-> before.buf) &*&
    [h/2]raw_vec::struct_RawVec_padding(vec_r) &*&
    ref_readonly_end_token(?raw_r, &(*vec_r).inner, h/4) &*& ref_initialized(raw_r) &*&
    [h/4](*(&(*vec_r).inner) |-> before.buf.inner) &*&
    ref_readonly_end_token(?inner_r, raw_r, h/8) &*& ref_initialized(inner_r) &*&
    [h/8](*raw_r |-> before.buf.inner) &*& [h/8](*inner_r |-> before.buf.inner) &*&
    if h == 1 {
        header == x &*& length == n &*& before.len == n &*& len == n &*&
        array_at_lft_(id.lft, (p as * &'a mut T) + n, vec::width(n, cap), _)
    } else {
        h == 1/2 &*& n < cap &*& len == n + 1 &*&
        vec::final_input(currentThread, id.lft, p as * &'a mut T, n + 1, [replacement]) &*&
        array_at_lft_(id.lft, (p as * &'a mut T) + (n + 1), 0, ?tail_) &*&
        ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
        [1/2](*x |-> ?shorter) &*& shorter.len == n &*& shorter.buf == before.buf &*&
        length == n
    };
@*/
{
    if !refs_match::<'a, 'b, T>/*@::<'a, 'b, T>@*/() {
        return Returned { original: value, popped: Some(replacement) };
    }
    //@ let t = currentThread;
    //@ vec::Vec_inv();
    // Check both padding types before reading the source header.
    //@ open_points_to_(x);
    //@ open_points_to(owner);
    //@ assert vec::struct_Vec_padding::<&'a mut T, A>(x);
    //@ assert vec::struct_Vec_padding::<&'b mut T, A>(owner);
    let old = unsafe { core::ptr::read::<Vec<&'b mut T, A>>(owner) };
    let short: Vec<&'a mut T, A> = old;
    unsafe { core::ptr::write(x, short) };
    //@ close_points_to(owner);
    //@ close_points_to(x);
    //@ assert *x |-> ?w;
    // The old prefix stays in the caller's heap. Only the header
    // ownership and at most one spare cell change type.
    //@ vec::move_header::<&'b mut T, &'a mut T, A>(t, v, w);
    //@ vec::prepare_slot::<&'b mut T, &'a mut T>(id.lft, p, n, cap);
    let pair;
    {
        //@ let_lft 'r = func_lft;
        pair = unsafe { vf_round_trip/*@::<&'a mut T, A, 'r>@*/(&mut *x, value, replacement) };
    }
    //@ assert *x |-> ?retired;
    //@ vec::move_header::<&'a mut T, &'b mut T, A>(t, retired, v);
    //@ vec::return_slot::<&'b mut T, &'a mut T>(id.lft, p, n, cap);
    pair
}

// The driver substitutes the unwind postcondition verbatim, with
// currentThread renamed to t. The popped slot is spare again.
/*@
lem recover_frame<'a, 'b, T, A>(t: thread_id_t, owner: *Vec<&'b mut T, A>, x: *Vec<&'a mut T, A>,
        v: Vec<&'b mut T, A>, id: std::alloc::alloc_id_t, p: * &'b mut T, cap: usize,
        n: usize, xs: list<&'b mut T>, ss: list<option<&'b mut T>>, replacement: &'a mut T)
    req RECOVER_OUT;
    ens thread_token(t) &*& *owner |-> v &*& *x |-?-> _ &*& Vec(t, v, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, ?after) &*&
        drop(vec::width(n, cap), after) == drop(vec::width(n, cap), ss) &*&
        if h == 1 { true } else { <&'a mut T>.own(t, replacement) };
{
    let base = p as * &'a mut T;
    if h == 1 {
        vec::restore_header(x, 1, before);
    } else {
        assert [1/2](*x |-> ?temp);
        vec::restore_header(header, 1/2, temp);
        end_ref_readonly(header);
        open vec::final_input(t, id.lft, base, n + 1, [replacement]);
        open points_to_at_lft(id.lft, base + n, replacement);
        close array_at_lft_(id.lft, base + n, 1, _);
        open Vec(t, before, id, base, cap, n + 1);
        close Vec(t, temp, id, base, cap, n);
    }
    assert *x |-> ?retired;
    vec::move_header::<&'a mut T, &'b mut T, A>(t, retired, v);
    vec::return_slot::<&'b mut T, &'a mut T>(id.lft, p, n, cap);
}
@*/
