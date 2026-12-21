#![no_std]

// The caller can reassemble Header after a normal return. On unwind rustc
// drops x before that step. construct.sh also checks the same Rust body
// when inside carries the closed Header ownership through the call.

pub struct Header<T> {
    pub data: T,
    pub len: usize,
}

unsafe fn inside<T, U>(x: &mut Header<T>, input: U)
//@ req thread_token(currentThread) &*& *x |-> ?v &*& <T>.own(currentThread, v.data) &*& <U>.own(currentThread, input);
//@ ens thread_token(currentThread) &*& *x |-> v &*& <T>.own(currentThread, v.data);
//@ on_unwind_ens thread_token(currentThread) &*& *x |-> v &*& <T>.own(currentThread, v.data);
{
    core::mem::drop(input)
}

unsafe fn outside<T, U>(mut x: Header<T>, input: U)
//@ req thread_token(currentThread) &*& <Header<T>>.own(currentThread, x) &*& <U>.own(currentThread, input);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    //@ assert *&x |-> ?old;
    //@ open <Header<T>>.own(currentThread, old);
    unsafe { inside(&mut x, input) };
    //@ assert *&x |-> ?v;
    //@ close <Header<T>>.own(currentThread, v);
}
