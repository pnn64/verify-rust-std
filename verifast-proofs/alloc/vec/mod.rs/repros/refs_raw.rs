pub(crate) unsafe fn start_of_slots<U, A: Allocator>(buf: *mut RawVec<U, A>) -> *mut U
//@ req *buf |-> ?v;
//@ ens *buf |-> v &*& result == v.inner.ptr.as_ptr() as *U;
//@ on_unwind_ens false;
{
    //@ open_points_to(buf);
    //@ open_points_to(&(*buf).inner);
    let ptr = unsafe { (*buf).inner.ptr };
    //@ close_points_to(&(*buf).inner);
    //@ close_points_to(buf);
    ptr.as_ptr() as *mut U
}
