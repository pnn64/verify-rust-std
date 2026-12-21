// Leave the replacement in the vector. The proof uses the standard
// mutable reference contents. The exact round trip separately tracks
// the value across the same operation using a second ghost cell.
//@ use std::result::Result;

fn update<'a, T, A: Allocator>(view: Loan<'a, T, A>, value: T, replacement: T)
    -> Result<T, Returned<T, T>>
/*@
req thread_token(currentThread) &*& *view.ptr |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, if n == cap { 0 } else { 1 }, ?spare) &*&
    vec::saved_tail(id.lft, p, n, cap, ?rest) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *view.ptr |-> ?w &*& w.buf == v.buf &*&
    if n == cap {
        w == v &*& Vec(currentThread, w, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
        array_at_lft_(id.lft, p + n, 0, spare) &*&
        result == Result::Err(returned::Returned::<T, T> { original: value, popped: replacement }) &*&
        <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement)
    } else {
        Vec(currentThread, w, id, p, cap, n + 1) &*& exists::<T>(?later) &*&
        array_at_lft(id.lft, p, n + 1, append(xs, [later])) &*& foreach(append(xs, [later]), own(currentThread)) &*&
        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), rest) &*&
        match result { Result::Ok(old) => <T>.own(currentThread, old), Result::Err(e) => false }
    };
@*/
/*@
PUSH_UNWIND
@*/
/*@
safety_proof {
    let t = _t;
    let x = view.ptr;
    open <Loan<'a, T, A>>.own(t, view);
    let receiver = contents::<T, A>(t, x);
    open_full_borrow(_q_a, 'a, receiver);
    open contents::<T, A>(t, x)();
    assert *x |-> ?init;
    assert Vec(t, init, ?aid, ?base, ?capacity, ?size);
    vec::Vec_inv();
    vec::split_spare(aid.lft, base, size, capacity);
    let outcome = call();
    match outcome {
        returning(answer) => {
            if size == capacity {
                close <returned::Returned<T, T>>.own(t, returned::Returned::<T, T> { original: value, popped: replacement });
            } else {
                open exists::<T>(?later);
                match answer { Result::Ok(old) => {} Result::Err(e) => {} }
            }
            close <std::result::Result<T, returned::Returned<T, T>>>.own(t, answer);
        }
        unwinding => {
            vec::restore_header(x, 1, init);
            vec::join_spare(aid.lft, base, size, capacity);
        }
    }
    close contents::<T, A>(t, x)();
    close_full_borrow(receiver);
    leak full_borrow('a, receiver);
}
@*/
{
    match view.ptr.push_within_capacity(value) {
        Err(original) => {
            //@ vec::join_spare(id.lft, p, n, cap);
            Err(Returned { original, popped: replacement })
        }
        Ok(slot) => {
            //@ let t = currentThread;
            //@ vec::Vec_inv();
            //@ open array_at_lft_(id.lft, p + (n + 1), 0, _);
            //@ open vec::saved_tail(id.lft, p, n, cap, _);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let local = begin_lifetime();
            //@ vec::issue(local, func_lft, 1/2, t, view.ptr, n);
            //@ let direct = <T>.full_borrow_content(t, slot);
            //@ open_full_borrow(1, local, direct);
            //@ open_full_borrow_content(t, slot);
            let original = core::mem::replace(slot, replacement);
            //@ close_full_borrow_content(t, slot);
            //@ close_full_borrow(direct);
            //@ leak full_borrow(local, direct);
            //@ end_lifetime(local);
            //@ vec::collect(local, t, view.ptr);
            //@ assert lifetime_token(func_lft);
            Ok(original)
        }
    }
}
