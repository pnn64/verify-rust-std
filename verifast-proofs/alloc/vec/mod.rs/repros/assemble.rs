/*@
pred parts<T, A>(t: thread_id_t, buf: raw_vec::RawVec<T, A>, n: usize) =
    RawVec(t, buf, ?id, ?p, ?cap) &*& n <= cap &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare);
@*/

// The caller also checks cleanup of both live inputs if assembly
// unwinds. The original build proof gives the stronger no-panic result.
pub unsafe fn assemble<'r, T, A: Allocator + 'r>(buf: RawVec<T, A>, n: usize) -> Vec<'r, T, A>
/*@
req thread_token(currentThread) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    parts(currentThread, buf, n);
@*/
/*@
ens thread_token(currentThread) &*& <indexed::Vec<'r, T, A>>.own(currentThread, result);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    let x = Vec::<'r, T, A> { buf, len: n, marker: PhantomData };
    //@ let b = x.buf;
    //@ open parts(currentThread, b, n);
    //@ assert RawVec(currentThread, b, ?id, ?p, ?cap);
    //@ close Vec::<'r, T, A>(currentThread, x, id, p, cap, n);
    //@ close <indexed::Vec<'r, T, A>>.own(currentThread, x);
    x
}
