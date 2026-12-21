// Move the allocator and the buffer exactly once. No reference is
// formed by casting one Vec or RawVec type to another.
pub(crate) unsafe fn take_header<T0, T1, A: Allocator>(old: &mut Vec<T0, A>) -> Vec<T1, A>
/*@
req *old |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
    std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &*&
    array_at_lft(id.lft, p as *T1, n, ?ys) &*& foreach(ys, own(currentThread)) &*&
    array_at_lft_(id.lft, (p as *T1) + n, cap - n, ?spare);
@*/
/*@
ens *old |-> v &*& Vec(currentThread, result, id, p as *T1, cap, n) &*&
    result.buf.inner == v.buf.inner &*& result.len == v.len &*& result.len == n &*&
    array_at_lft(id.lft, p as *T1, n, ys) &*& foreach(ys, own(currentThread)) &*&
    array_at_lft_(id.lft, (p as *T1) + n, cap - n, spare);
@*/
//@ on_unwind_ens false;
{
    //@ open Vec(currentThread, v, id, p, cap, n);
    //@ open_points_to(old);
    let len = old.len;
    //@ close_points_to(&(*old).buf);
    let buf = unsafe { crate::raw_vec::take_inner::<T0, T1, A>(&mut old.buf) };
    //@ open_points_to(&(*old).buf);
    //@ close_points_to(old);
    let out = Vec { buf, len };
    //@ close Vec(currentThread, out, id, p as *T1, cap, n);
    out
}
