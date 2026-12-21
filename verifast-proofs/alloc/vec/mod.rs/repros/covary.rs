// A temporary annotation on the original vector's closed borrow. The
// underlying Vec and RawVec have no lifetime or variance markers. The
// outer reference and the requested access interval can shrink separately.
// Borrow rules adapted from loans.rs and receiver.rs (LICENSE-VeriFast).
#[repr(transparent)]
struct Borrowed<'a, 'r, T, A: Allocator> {
    ptr: &'a mut Vec<T, A>,
    access: PhantomData<&'r ()>,
    _t: PhantomData<T>,
    _a: PhantomData<A>,
}

/*@
pred_ctor named<T, A>(t: thread_id_t, x: *Vec<T, A>, upper: lifetime_t)() =
    contents::<T, A>(t, x)() &*& lifetime_inclusion(upper, lft_of_type::<A>()) == true;

// Keep the original bound under the borrow when changing the public
// lifetime parameters. Only the weaker relation is exposed to the client.
pred<'a, 'r, T, A> <Borrowed<'a, 'r, T, A>>.own(t, b) =
    exists::<lifetime_t>(?upper) &*& lifetime_inclusion('r, upper) == true &*&
    full_borrow('a, named::<T, A>(t, b.ptr, upper));

lem name_borrow<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, upper: lifetime_t)
    req full_borrow(k, contents::<T, A>(t, x)) &*& lifetime_inclusion(upper, lft_of_type::<A>()) == true;
    ens full_borrow(k, named::<T, A>(t, x, upper));
{
    let plain = contents::<T, A>(t, x);
    let labeled = named::<T, A>(t, x, upper);
    produce_lem_ptr_chunk implies(plain, labeled)() {
        close named::<T, A>(t, x, upper)();
    } {
        produce_lem_ptr_chunk implies(labeled, plain)() {
            open named::<T, A>(t, x, upper)();
        } {
            full_borrow_implies(k, plain, labeled);
        }
    }
}

lem read_index<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, upper: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, named::<T, A>(t, x, upper));
    ens [q]lifetime_token(k) &*& full_borrow(k, contents::<T, A>(t, x)) &*&
        lifetime_inclusion(upper, lft_of_type::<A>()) == true;
{
    let plain = contents::<T, A>(t, x);
    let labeled = named::<T, A>(t, x, upper);
    open_full_borrow_strong_(k, labeled);
    open named::<T, A>(t, x, upper)();
    produce_lem_ptr_chunk restore_full_borrow_(True, plain, labeled)() {
        open True();
        close named::<T, A>(t, x, upper)();
    } {
        close True();
        close_full_borrow_strong_();
    }
}

lem Borrowed_own_mono<'a0, 'a1, 'r0, 'r1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Borrowed_own::<'a0, 'r0, T, A>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('r1, 'r0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        Borrowed_own::<'a1, 'r1, T, A>(t, Borrowed::<'a1, 'r1, T, A> { ptr: v.ptr as *_ });
{
    open Borrowed_own::<'a0, 'r0, T, A>(t, v);
    assert exists::<lifetime_t>(?upper);
    lifetime_inclusion_trans('r1, 'r0, upper);
    full_borrow_mono('a0, 'a1, named::<T, A>(t, v.ptr, upper));
    close Borrowed_own::<'a1, 'r1, T, A>(t, Borrowed::<'a1, 'r1, T, A> { ptr: v.ptr as *_ });
}

lem Borrowed_send<'a, 'r, T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& is_Send(typeid(A)) == true &*&
        Borrowed_own::<'a, 'r, T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Borrowed_own::<'a, 'r, T, A>(t1, v);
{
    open Borrowed_own::<'a, 'r, T, A>(t0, v);
    assert exists::<lifetime_t>(?upper);
    let here = named::<T, A>(t0, v.ptr, upper);
    let there = named::<T, A>(t1, v.ptr, upper);
    produce_lem_ptr_chunk implies(here, there)() {
        open named::<T, A>(t0, v.ptr, upper)();
        send_contents::<T, A>(t0, t1, v.ptr);
        close named::<T, A>(t1, v.ptr, upper)();
    } {
        produce_lem_ptr_chunk implies(there, here)() {
            open named::<T, A>(t1, v.ptr, upper)();
            send_contents::<T, A>(t1, t0, v.ptr);
            close named::<T, A>(t0, v.ptr, upper)();
        } {
            full_borrow_implies('a, here, there);
        }
    }
    close Borrowed_own::<'a, 'r, T, A>(t1, v);
}
@*/

// The two lifetimes need no ordering until a reference escapes.
fn shorten<'a: 'b, 'r: 's, 'b, 's, T, A: Allocator>(view: Borrowed<'a, 'r, T, A>)
    -> Borrowed<'b, 's, T, A>
/*@
req <Borrowed<'a, 'r, T, A>>.own(currentThread, view) &*&
    lifetime_inclusion('b, 'a) == true &*& lifetime_inclusion('s, 'r) == true;
@*/
/*@
ens <Borrowed<'b, 's, T, A>>.own(currentThread, result) &*& result.ptr == view.ptr;
@*/
//@ on_unwind_ens false;
{
    //@ open Borrowed_own::<'a, 'r, T, A>(currentThread, view);
    //@ assert exists::<lifetime_t>(?upper);
    //@ lifetime_inclusion_trans('s, 'r, upper);
    //@ full_borrow_mono('a, 'b, named::<T, A>(currentThread, view.ptr, upper));
    //@ close Borrowed_own::<'b, 's, T, A>(currentThread, Borrowed::<'b, 's, T, A> { ptr: view.ptr as *_ });
    view
}

// Arbitrary ordinary loan. Label it with A's full type lifetime, then
// return exactly the incoming permission, including the same fraction.
fn existing<'a, T, A: Allocator>(view: Loan<'a, T, A>) -> Loan<'a, T, A>
//@ req [?q]lifetime_token('a) &*& Loan_own::<'a, T, A>(currentThread, view);
//@ ens [q]lifetime_token('a) &*& Loan_own::<'a, T, A>(currentThread, result) &*& result == view;
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ open Loan_own::<'a, T, A>(t, view);
    //@ let upper = lft_of_type::<A>();
    //@ name_borrow::<T, A>('a, t, view.ptr, upper);
    //@ read_index::<T, A>('a, t, view.ptr, upper);
    //@ close Loan_own::<'a, T, A>(t, view);
    view
}

// The caller needs the slot for the requested interval only. The
// underlying full borrow can remain closed for a longer lifetime.
fn deliver<'a: 'r, 'r, T, A: Allocator>(b: Borrowed<'a, 'r, T, A>, value: T)
    -> Result<&'r mut T, T>
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?q]lifetime_token('a) &*& lifetime_inclusion('r, 'a) == true &*&
    Borrowed_own::<'a, 'r, T, A>(t, b) &*& <T>.own(t, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(p) => full_borrow('r, <T>.full_borrow_content(t, p)),
        Result::Err(a) => a == value &*& <T>.own(t, a)
    };
@*/
/*@
// PUSH_VIEW
@*/
/*@
safety_proof {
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
    //@ open Borrowed_own::<'a, 'r, T, A>(t, b);
    //@ open exists::<lifetime_t>(?upper);
    //@ read_index::<T, A>('a, t, x, upper);
    //@ lifetime_inclusion_trans('r, upper, lft_of_type::<A>());
    // SAFETY: read_index restored the ordinary closed borrow required by push.
    match unsafe { x.vf_push_within_capacity(input.take().unwrap()) } {
        Err(original) => Err(original),
        Ok(p) => {
            //@ vec::grant::<T, A>('a, 'r, t, p);
            Ok(p)
        }
    }
}

// The input lifetimes can be unrelated. Keep the receiver lifetime
// unchanged and narrow the requested access to a common subregion.
fn overlap<'a: 's, 'r: 's, 's, T, A: Allocator>(b: Borrowed<'a, 'r, T, A>, value: T)
    -> Result<&'s mut T, T>
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?q]lifetime_token('a) &*& lifetime_inclusion('s, 'a) == true &*& lifetime_inclusion('s, 'r) == true &*&
    Borrowed_own::<'a, 'r, T, A>(t, b) &*& <T>.own(t, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(p) => full_borrow('s, <T>.full_borrow_content(t, p)),
        Result::Err(a) => a == value &*& <T>.own(t, a)
    };
@*/
/*@
// PUSH_VIEW
@*/
/*@
safety_proof {
    let outcome = call();
    match outcome {
        returning(ret) => {
            match ret {
                Result::Ok(p) => { close_ref_mut_own::<'s, T>(_t, p); }
                Result::Err(a) => {}
            }
            close <std::result::Result<&'s mut T, T>>.own(_t, ret);
        }
        unwinding => { vec::unwind_push(_t, b.ptr, 'a, _q_a); }
    }
}
@*/
{
    let mut input = Some(value);
    let scoped = shorten/*@::<'a, 'r, 'a, 's, T, A>@*/(b);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    deliver/*@::<'a, 's, T, A>@*/(scoped, input.take().unwrap())
}

// SAFETY: the caller supplies the named borrow of the original Vec
// and proves that A outlives the chosen access lifetime. Giving that
// lifetime a Rust name lets the verifier check construction of the view.
unsafe fn attach<'a: 'r, 'r, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T)
    -> Result<&'r mut T, T>
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?q]lifetime_token('a) &*& lifetime_inclusion('r, 'a) == true &*&
    lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    full_borrow('a, named::<T, A>(t, x, lft_of_type::<A>())) &*& <T>.own(t, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(p) => full_borrow('r, <T>.full_borrow_content(t, p)),
        Result::Err(a) => a == value &*& <T>.own(t, a)
    };
@*/
/*@
// PUSH_POINTER
@*/
{
    let mut input = Some(value);
    let view = Borrowed { ptr: x, access: PhantomData, _t: PhantomData, _a: PhantomData };
    //@ close exists(lft_of_type::<A>());
    //@ close Borrowed_own::<'a, 'r, T, A>(t, view);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    overlap/*@::<'a, 'r, 'r, T, A>@*/(view, input.take().unwrap())
}
