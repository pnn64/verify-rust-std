// Append this client to the lifetime-indexed module. The buffer must
// already contain exactly the given prefix. No allocation occurs here.
use crate::returned::Returned;

unsafe fn construct<'r, T, A: Allocator + 'r>(buf: RawVec<T, A>, len: usize, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    RawVec(currentThread, buf, ?id, ?p, ?cap) &*& len <= cap &*&
    array_at_lft(id.lft, p, len, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + len, cap - len, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    let mut x = unsafe { build/*@::<'r, T, A>@*/(buf, len) };
    //@ close_points_to(&x);
    let pair;
    {
        //@ let_lft 's = func_lft;
        pair = crate::indexed_client::round_trip/*@::<T, A, 's, 'r>@*/(&mut x, value, replacement);
    }
    //@ assert *(&x) |-> ?last;
    //@ assert last.buf == buf;
    //@ assert last.len == len;
    //@ assert Vec::<'r, T, A>(currentThread, last, id, p, cap, len);
    //@ assert array_at_lft(id.lft, p, len, xs);
    //@ assert foreach(xs, own(currentThread));
    //@ assert array_at_lft_(id.lft, p + len, cap - len, if len == cap { spare } else { cons(some(replacement), tail(spare)) });
    //@ close <Vec<'r, T, A>>.own(currentThread, last);
    //@ close <std::option::Option<T>>.own(currentThread, pair.popped);
    //@ close <returned::Returned<T, std::option::Option<T>>>.own(currentThread, pair);
    //@ open_points_to(&x);
    let out = unsafe { finish(x, pair) };
    //@ open <returned::Returned<T, std::option::Option<T>>>.own(currentThread, out);
    //@ open <std::option::Option<T>>.own(currentThread, out.popped);
    out
}

// The caller needs no chosen region, outlives hypothesis or extra token.
unsafe fn scoped_use<T, A: Allocator>(buf: RawVec<T, A>, len: usize, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*&
    RawVec(currentThread, buf, ?id, ?p, ?cap) &*& len <= cap &*&
    array_at_lft(id.lft, p, len, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + len, cap - len, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    //@ let ka = lft_of_type::<A>();
    //@ let part = lifetime_token_trade(func_lft, 1/2, ka);
    let pair;
    {
        //@ let_lft 'r = ka;
        pair = unsafe { construct/*@::<'r, T, A>@*/(buf, len, value, replacement) };
    }
    //@ lifetime_token_trade_back(part, ka);
    pair
}
