// Return the original RawVec with its allocator field still borrowed.
/*@
pred held<T, A>(t: thread_id_t, buf: *RawVec<T, A>, v: RawVec<T, A>, id: alloc_id_t, b: lifetime_t) =
    struct_RawVec_padding(buf) &*& struct_RawVecInner_padding(&(*buf).inner) &*&
    (*buf).inner.ptr |-> v.inner.ptr &*& (*buf).inner.cap |-> v.inner.cap &*&
    vec::return_allocator(t, &(*buf).inner.alloc, id, b);
@*/

pub(crate) unsafe fn lend_field<'a, 'b: 'a, T, A: Allocator>(buf: &'b mut RawVec<T, A>, n: usize)
    -> crate::vec::Vec<T, &'a A>
/*@
req [?q]lifetime_token('b) &*& lifetime_inclusion('a, 'b) == true &*&
    *buf |-> ?v &*& RawVec(currentThread, v, ?id, ?p, ?capacity) &*& n <= capacity &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, ?spare);
@*/
/*@
ens [q]lifetime_token('b) &*& held(currentThread, buf, v, id, 'b) &*&
    vec::Vec::<T, &'a A>(currentThread, result, id, p, capacity, n) &*& result.len == n &*&
    result.buf.inner.ptr == v.inner.ptr &*& result.buf.inner.cap == v.inner.cap &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, capacity - n, spare);
@*/
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ open RawVec(t, v, id, p, capacity);
    //@ open_points_to(buf);
    //@ open_points_to(&(*buf).inner);
    //@ let owner = &(*buf).inner.alloc;
    //@ close vec::buffer_parts::<T, A>(t, v.inner.ptr, v.inner.cap, owner, id, p, capacity);
    let out = unsafe {
        crate::vec::lend_short/*@::<'a, 'b, T, A>@*/(buf.inner.ptr, buf.inner.cap, n, &mut buf.inner.alloc)
    };
    //@ leak std::alloc::Allocator::<&'b A>(t, _, id);
    //@ close held(t, buf, v, id, 'b);
    out
}
