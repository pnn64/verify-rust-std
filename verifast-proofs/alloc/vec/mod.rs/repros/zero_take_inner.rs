// The caller retires the old header under ManuallyDrop. It retains
// physical storage for that header but no RawVec ownership for it.
pub(crate) unsafe fn take_inner<T0, T1, A: Allocator>(old: &mut RawVec<T0, A>) -> RawVec<T1, A>
/*@
req *old |-> ?v &*& RawVec(currentThread, v, ?id, ?p, ?cap) &*&
    std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
    std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
@*/
/*@
ens *old |-> v &*& RawVec(currentThread, result, id, p as *T1, cap) &*& result.inner == v.inner;
@*/
//@ on_unwind_ens false;
{
    //@ open RawVec(currentThread, v, id, p, cap);
    //@ open RawVecInner(currentThread, v.inner, _, _, _, _);
    //@ open_points_to(old);
    let inner = unsafe { core::ptr::read(&raw mut old.inner) };
    //@ close_points_to(old);
    let out = RawVec { inner, _marker: PhantomData };
    //@ close RawVecInner(currentThread, out.inner, Layout::new::<T1>(), id, p as *u8, cap);
    //@ close RawVec(currentThread, out, id, p as *T1, cap);
    out
}
