/*@
pred ready<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T,
                 cap: usize, n: usize, xs: list<T>, spare: list<option<T>>) =
    *x |-> v &*& Vec(t, v, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, spare);

pred suspended<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, b: lifetime_t) =
    struct_Vec_padding(x) &*& (*x).len |-> v.len &*& raw_vec::held(t, &(*x).buf, v.buf, id, b);

pred active<'a, T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T,
                      cap: usize, n: usize, xs: list<T>, spare: list<option<T>>, b: lifetime_t, w: Vec<T, &'a A>) =
    suspended(t, x, v, id, b) &*& v.len == n &*& 0 <= n &*&
    lifetime_inclusion('a, id.lft) == true &*& Vec::<T, &'a A>(t, w, id, p, cap, n) &*& w.len == n &*&
    w.buf.inner.ptr == v.buf.inner.ptr &*& w.buf.inner.cap == v.buf.inner.cap &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, spare);
@*/

// Move the buffer permissions into the temporary header. The source
// retains its field storage and the key to ending the allocator loan.
#[unstable(feature = "proofs", issue = "none")]
pub unsafe fn lend<'a, 'b: 'a, T, A: Allocator>(x: &'b mut Vec<T, A>) -> Vec<T, &'a A>
/*@
req [?q]lifetime_token('b) &*& lifetime_inclusion('a, 'b) == true &*&
    lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
    ready(currentThread, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare);
@*/
/*@
ens [q]lifetime_token('b) &*& active::<'a, T, A>(currentThread, x, v, id, p, cap, n, xs, spare, 'b, result);
@*/
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ open ready(t, x, v, id, p, cap, n, xs, spare);
    //@ Vec_inv();
    //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
    //@ open Vec(t, v, id, p, cap, n);
    //@ open_points_to(x);
    //@ close_points_to(&(*x).buf);
    let w = unsafe { crate::raw_vec::lend_field/*@::<'a, 'b, T, A>@*/(&mut x.buf, x.len) };
    //@ close suspended(t, x, v, id, 'b);
    //@ close active::<'a, T, A>(t, x, v, id, p, cap, n, xs, spare, 'b, w);
    w
}

/*@
// A temporary header has gone out of use. Keep the actual block and
// the initialized prefix separate from the suspended allocator field.
pred retired<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T,
                   cap: usize, n: usize, xs: list<T>, spare: list<option<T>>, b: lifetime_t) =
    suspended(t, x, v, id, b) &*& v.len == n &*& 0 <= n &*& n <= cap &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, spare) &*&
    cap == raw_vec::logical_capacity(v.buf.inner.cap, std::mem::size_of::<T>()) &*&
    p as *u8 == v.buf.inner.ptr.as_ptr() &*&
    p as usize % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(p) == true &*&
    Layout::new::<T>().repeat(cap) == some(pair(?layout, ?stride)) &*&
    if cap * std::mem::size_of::<T>() == 0 { true } else { std::alloc::alloc_block_in(id, p as *u8, layout) };

// Cleanup can begin before the loan is made or after the temporary
// header is retired. Neither case exposes the owner to the caller yet.
pred returned_buffer<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: alloc_id_t, p: *T,
                           cap: usize, n: usize, xs: list<T>, spare: list<option<T>>, b: lifetime_t) =
    exists::<bool>(?lent) &*& if lent {
        retired(t, x, v, id, p, cap, n, xs, spare, b)
    } else {
        ready(t, x, v, id, p, cap, n, xs, spare)
    };

lem cancel<T, A>(t: thread_id_t, x: *Vec<T, A>, b: lifetime_t)
    req ready(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare);
    ens returned_buffer(t, x, v, id, p, cap, n, xs, spare, b);
{
    close exists(false);
    close returned_buffer(t, x, v, id, p, cap, n, xs, spare, b);
}

lem retire<'a, T, A>(t: thread_id_t, x: *Vec<T, A>, w: Vec<T, &'a A>)
    req active::<'a, T, A>(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?b, w);
    ens returned_buffer(t, x, v, id, p, cap, n, xs, spare, b);
{
    open active::<'a, T, A>(t, x, v, id, p, cap, n, xs, spare, b, w);
    open Vec::<T, &'a A>(t, w, id, p, cap, n);
    open raw_vec::RawVec::<T, &'a A>(t, w.buf, id, p, cap);
    open raw_vec::RawVecInner::<&'a A>(t, w.buf.inner, _, id, _, cap);
    leak std::alloc::Allocator::<&'a A>(t, w.buf.inner.alloc, id);
    std::alloc::Layout_inv(Layout::new::<T>());
    close retired(t, x, v, id, p, cap, n, xs, spare, b);
    close exists(true);
    close returned_buffer(t, x, v, id, p, cap, n, xs, spare, b);
}

// All fields except the logical allocator value are preserved.
fix same_header<T, A>(v: Vec<T, A>, w: Vec<T, A>) -> bool {
    w.len == v.len && w.buf.inner.ptr == v.buf.inner.ptr && w.buf.inner.cap == v.buf.inner.cap
}

lem resume<T, A>(t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req returned_buffer(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare, ?b) &*& [_]lifetime_dead_token(b);
    ens ready(t, x, ?w, id, p, cap, n, xs, spare) &*& same_header(v, w) == true;
{
    open returned_buffer(t, x, v, id, p, cap, n, xs, spare, b);
    open exists::<bool>(?lent);
    if lent {
        open retired(t, x, v, id, p, cap, n, xs, spare, b);
        open suspended(t, x, v, id, b);
        let buf = &(*x).buf;
        open raw_vec::held(t, buf, v.buf, id, b);
        recover_allocator(t, &(*buf).inner.alloc, id, b);
        close_points_to(x);
        assert *x |-> ?w;
        std::alloc::Layout_inv(Layout::new::<T>());
        close raw_vec::RawVecInner(t, w.buf.inner, Layout::new::<T>(), id, p as *u8, cap);
        close raw_vec::RawVec(t, w.buf, id, p, cap);
        close Vec(t, w, id, p, cap, n);
        close ready(t, x, w, id, p, cap, n, xs, spare);
    }
}
@*/
