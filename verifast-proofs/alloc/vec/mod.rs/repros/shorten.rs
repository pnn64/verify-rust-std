/*@
fix shorter<'a, 'b, T, A>(v: Vec<T, &'b A>) -> Vec<T, &'a A> {
    Vec::<T, &'a A> {
        buf: raw_vec::RawVec::<T, &'a A> {
            inner: raw_vec::RawVecInner::<&'a A> {
                ptr: v.buf.inner.ptr, cap: v.buf.inner.cap, alloc: v.buf.inner.alloc
            }
        },
        len: v.len
    }
}

// Only real callers may obtain A's interpretation here. Both coercions
// preserve the pointer, allocator identity, logical capacity and length.
lem shorten_header<'a, 'b, T, A>(t: thread_id_t, v: Vec<T, &'b A>)
    nonghost_callers_only
    req Vec::<T, &'b A>(t, v, ?id, ?p, ?cap, ?n) &*& lifetime_inclusion('a, 'b) == true &*&
        [_]std::alloc::Allocator_share('b, t, v.buf.inner.alloc, id);
    ens Vec::<T, &'a A>(t, shorter::<'a, 'b, T, A>(v), id, p, cap, n) &*&
        std::alloc::Allocator::<&'b A>(t, v.buf.inner.alloc, id);
{
    open Vec(t, v, id, p, cap, n);
    open raw_vec::RawVec(t, v.buf, id, p, cap);
    open raw_vec::RawVecInner(t, v.buf.inner, _, _, _, _);
    produce_type_interp::<A>();
    std::alloc::Allocator_share_mono::<A>('b, 'a, t, v.buf.inner.alloc);
    leak type_interp::<A>();
    std::alloc::close_Allocator_ref::<'a, A>(t, v.buf.inner.alloc);
    let w = shorter::<'a, 'b, T, A>(v);
    close raw_vec::RawVecInner(t, w.buf.inner, Layout::new::<T>(), id, v.buf.inner.ptr.as_ptr(), cap);
    close raw_vec::RawVec(t, w.buf, id, p, cap);
    close Vec(t, w, id, p, cap, n);
}
@*/

// The Rust body is a by-value coercion. Keep the original allocator
// reference resource in the postcondition. The shorter one comes from
// the persistent share for this same allocator and allocation ID.
pub(crate) unsafe fn shorten<'a, 'b: 'a, T, A: Allocator>(v: Vec<T, &'b A>) -> Vec<T, &'a A>
/*@
req Vec::<T, &'b A>(currentThread, v, ?id, ?p, ?cap, ?n) &*& lifetime_inclusion('a, 'b) == true &*&
    [_]std::alloc::Allocator_share('b, currentThread, v.buf.inner.alloc, id);
@*/
/*@
ens Vec::<T, &'a A>(currentThread, result, id, p, cap, n) &*&
    std::alloc::Allocator::<&'b A>(currentThread, v.buf.inner.alloc, id) &*&
    result == shorter::<'a, 'b, T, A>(v);
@*/
//@ on_unwind_ens false;
{
    //@ shorten_header::<'a, 'b, T, A>(currentThread, v);
    v
}
