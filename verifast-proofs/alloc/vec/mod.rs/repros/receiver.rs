// Use the indexed ownership of the *value* stored in the original Vec.
// The pointer and the borrow lifetime stay unchanged. No pointer cast.
// Based on index.rs and repros/closed_lemmas.rs (LICENSE-VeriFast).
/*@
pred_ctor named<'r, T, A>(t: thread_id_t, x: *Vec<T, A>)() =
    *x |-> ?v &*& indexed::Vec_own::<'r, T, A>(t, indexed::tag::<'r, T, A>(v));

lem name_value<'r, T, A>(t: thread_id_t, x: *Vec<T, A>)
    req contents::<T, A>(t, x)() &*& lifetime_inclusion('r, lft_of_type::<A>()) == true;
    ens named::<'r, T, A>(t, x)();
{
    open contents::<T, A>(t, x)();
    assert *x |-> ?v;
    close indexed::ordinary(t, v);
    indexed::give_index::<'r, T, A>(t, v);
    close named::<'r, T, A>(t, x)();
}

lem forget_value<'r, T, A>(t: thread_id_t, x: *Vec<T, A>)
    req named::<'r, T, A>(t, x)();
    ens contents::<T, A>(t, x)() &*& lifetime_inclusion('r, lft_of_type::<A>()) == true;
{
    open named::<'r, T, A>(t, x)();
    assert *x |-> ?v;
    let w = indexed::tag::<'r, T, A>(v);
    open indexed::Vec_own::<'r, T, A>(t, w);
    close indexed::Vec_own::<'r, T, A>(t, w);
    indexed::remove_index::<'r, T, A>(t, v);
    open indexed::ordinary(t, v);
    close contents::<T, A>(t, x)();
}

// The index can be attached without opening the incoming borrow.
// In particular, k can be longer than the index.
lem name_borrow<'r, T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    req full_borrow(k, contents::<T, A>(t, x)) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true;
    ens full_borrow(k, named::<'r, T, A>(t, x));
{
    let plain = contents::<T, A>(t, x);
    let labeled = named::<'r, T, A>(t, x);
    produce_lem_ptr_chunk implies(plain, labeled)() {
        name_value::<'r, T, A>(t, x);
    } {
        produce_lem_ptr_chunk implies(labeled, plain)() {
            forget_value::<'r, T, A>(t, x);
        } {
            full_borrow_implies(k, plain, labeled);
        }
    }
}

// Read the index from the protected value, then restore the same
// ordinary borrow. Do not retain any independent copy of the value.
lem read_index<'r, T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, named::<'r, T, A>(t, x));
    ens [q]lifetime_token(k) &*& full_borrow(k, contents::<T, A>(t, x)) &*&
        lifetime_inclusion('r, lft_of_type::<A>()) == true;
{
    let plain = contents::<T, A>(t, x);
    let labeled = named::<'r, T, A>(t, x);
    open_full_borrow_strong_(k, labeled);
    forget_value::<'r, T, A>(t, x);
    produce_lem_ptr_chunk restore_full_borrow_(True, plain, labeled)() {
        open True();
        name_value::<'r, T, A>(t, x);
    } {
        close True();
        close_full_borrow_strong_();
    }
}

lem restore_receiver<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    req full_borrow(k, contents::<T, A>(t, x));
    ens full_borrow(k, vec::Vec_full_borrow_content::<T, A>(t, x));
{
    let receiver = vec::Vec_full_borrow_content::<T, A>(t, x);
    let plain = contents::<T, A>(t, x);
    produce_lem_ptr_chunk implies(plain, receiver)() {
        open contents::<T, A>(t, x)();
        assert *x |-> ?w;
        close <vec::Vec<T, A>>.own(t, w);
        open_points_to(x);
        close_points_to(&(*x).buf);
        close vec::Vec_full_borrow_content::<T, A>(t, x)();
    } {
        produce_lem_ptr_chunk implies(receiver, plain)() {
            open vec::Vec_full_borrow_content::<T, A>(t, x)();
            open <vec::Vec<T, A>>.own(t, ?v);
            open_points_to(&(*x).buf);
            close_points_to(x);
            close contents::<T, A>(t, x)();
        } {
            full_borrow_implies(k, plain, receiver);
        }
    }
}
@*/

fn existing<'a, T, A: Allocator>(x: &'a mut Vec<T, A>) -> &'a mut Vec<T, A>
//@ req [?q]lifetime_token('a) &*& full_borrow('a, vec::Vec_full_borrow_content::<T, A>(currentThread, x));
//@ ens [q]lifetime_token('a) &*& full_borrow('a, vec::Vec_full_borrow_content::<T, A>(currentThread, x)) &*& result == x;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ vec::ordinary_receiver::<T, A>('a, t, x);
    //@ let ka = lft_of_type::<A>();
    //@ let part = lifetime_token_trade(func_lft, 1/2, ka);
    {
        //@ let_lft 'r = ka;
        //@ name_borrow::<'r, T, A>('a, t, x);
        //@ read_index::<'r, T, A>('a, t, x);
    }
    //@ lifetime_token_trade_back(part, ka);
    //@ restore_receiver::<T, A>('a, t, x);
    x
}

use core::marker::PhantomData;

// The index is invariant. The only data field has its original Rust type.
// The local marker keeps this supplementary client on its calling thread.
#[repr(transparent)]
struct Borrowed<'a, 'r, T, A: Allocator> {
    ptr: &'a mut Vec<T, A>,
    index: PhantomData<fn(&'r ()) -> &'r ()>,
    local: PhantomData<*mut ()>,
}

/*@
pred<'a, 'r, T, A> <Borrowed<'a, 'r, T, A>>.own(t, b) =
    full_borrow('a, named::<'r, T, A>(t, b.ptr));

lem Borrowed_own_mono<'a0, 'a1, 'r, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Borrowed_own::<'a0, 'r, T, A>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& Borrowed_own::<'a1, 'r, T, A>(t, Borrowed::<'a1, 'r, T, A> { ptr: v.ptr as *_ });
{
    open Borrowed_own::<'a0, 'r, T, A>(t, v);
    full_borrow_mono('a0, 'a1, named::<'r, T, A>(t, v.ptr));
    close Borrowed_own::<'a1, 'r, T, A>(t, Borrowed::<'a1, 'r, T, A> { ptr: v.ptr as *_ });
}
@*/

// The only connection to the allocator is inside the borrowed header.
// Rust checks that the receiver covers the entire result lifetime.
fn deliver<'a: 'r, 'r, T, A: Allocator>(b: Borrowed<'a, 'r, T, A>, value: T)
    -> Result<&'r mut T, T>
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?q]lifetime_token('a) &*& lifetime_inclusion('r, 'a) == true &*&
    full_borrow('a, named::<'r, T, A>(t, b.ptr)) &*& <T>.own(t, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(p) => full_borrow('r, <T>.full_borrow_content(t, p)),
        Result::Err(a) => a == value &*& <T>.own(t, a)
    };
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    PUSH_FAILURE
@*/
/*@
safety_proof {
    open Borrowed_own::<'a, 'r, T, A>(_t, b);
    let outcome = call();
    match outcome {
        returning(ret) => {
            match ret {
                Result::Ok(p) => { close_ref_mut_own::<'r, T>(_t, p); }
                Result::Err(a) => {}
            }
            close <std::result::Result<&'r mut T, T>>.own(_t, ret);
        }
        unwinding => { vec::unwind_push(_t, b.ptr, 'a, _q_a); }
    }
}
@*/
{
    let mut input = Some(value);
    let x = b.ptr;
    //@ close <std::option::Option<T>>.own(t, Option::None);
    //@ read_index::<'r, T, A>('a, t, x);
    match unsafe { x.vf_push_within_capacity(input.take().unwrap()) } {
        Err(original) => Err(original),
        Ok(p) => {
            //@ vec::grant::<T, A>('a, 'r, t, p);
            Ok(p)
        }
    }
}

// The verifier needs a named Rust lifetime here. Only this small helper
// builds the view. Its contract is the one above, on the original pointer.
// SAFETY: the caller must provide the indexed value under the same loan.
unsafe fn attach<'a: 'r, 'r, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T)
    -> Result<&'r mut T, T>
// ATTACH_CONTRACT
{
    let view = Borrowed { ptr: x, index: PhantomData, local: PhantomData };
    deliver/*@::<'a, 'r, T, A>@*/(view, value)
}
