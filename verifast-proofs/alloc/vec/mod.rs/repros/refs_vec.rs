/*@
fix shorter_header<'a, 'b, T, A>(v: Vec<&'b mut T, A>) -> Vec<&'a mut T, A> {
    Vec::<&'a mut T, A> { buf: raw_vec::RawVec::<&'a mut T, A> { inner: v.buf.inner }, len: v.len }
}
@*/

pub(crate) unsafe fn shift<'a, 'b: 'a, T: 'b, A: Allocator>(x: *mut Vec<&'a mut T, A>)
/*@
req *x |-> ?w &*& Vec::<&'b mut T, A>(currentThread, ?v, ?id, ?p, ?cap, ?n) &*&
    w == shorter_header::<'a, 'b, T, A>(v) &*& lifetime_inclusion('a, 'b) == true &*&
    std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &*&
    std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>() &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, exclusive::<'b, T>(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _);
@*/
/*@
ens *x |-> w &*& Vec(currentThread, w, id, p as * &'a mut T, cap, n) &*& w.len == n &*&
    array_at_lft(id.lft, p as * &'a mut T, n, shorter_refs::<'a, 'b, T>(xs)) &*&
    foreach(shorter_refs::<'a, 'b, T>(xs), own(currentThread)) &*&
    array_at_lft_(id.lft, (p as * &'a mut T) + n, cap - n, _);
@*/
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ Vec_inv2();
    //@ open Vec(t, v, id, p, cap, n);
    //@ open raw_vec::RawVec(t, v.buf, id, p, cap);
    //@ open raw_vec::RawVecInner(t, v.buf.inner, _, _, _, _);
    //@ open_points_to(x);
    let count = unsafe { (*x).len };
    //@ close_points_to(&(*x).buf);
    let base = unsafe { crate::raw_vec::start_of_slots/*@::<&'a mut T, A>@*/(&raw mut (*x).buf) };
    //@ open_points_to(&(*x).buf);
    //@ close_points_to(x);
    // The header has moved, but the initialized array still has its
    // original lifetime. Walk it with the original typed pointer.
    let src: *mut &'b mut T = unsafe { retype/*@::<&'a mut T, &'b mut T>@*/(base) };
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
    //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
    unsafe { shorten_all/*@::<'a, 'b, T>@*/(src, count) };
    //@ lifetime_token_trade_back(q, id.lft);
    //@ raw_vec::move_spare::<&'b mut T, &'a mut T>(id.lft, p + n, cap - n);
    //@ close raw_vec::RawVecInner(t, w.buf.inner, Layout::new::<&'a mut T>(), id, v.buf.inner.ptr.as_ptr(), cap);
    //@ close raw_vec::RawVec(t, w.buf, id, p as * &'a mut T, cap);
    //@ close Vec(t, w, id, p as * &'a mut T, cap, n);
}
