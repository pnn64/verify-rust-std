// Test-only adapter for forward.rs. The existing borrow, the temporary
// allocator loan and its repayment all live in one crate. The ordinary
// predicate is copied from the original Vec proof (LICENSE-VeriFast).
/*@
inductive phase = running | dropping;

pred plain<T, A, V>(t: thread_id_t, p: *V) =
    *(p as *Vec<T, A>) |-> ?v &*& ordinary(t, v);
@*/

// An existing, unguarded loan. No allocator token in this type.
use core::marker::PhantomData;
struct Access<'b, T, A: Allocator> {
    ptr: &'b mut Vec<T, A>,
    local: PhantomData<*mut ()>,
}

/*@
pred_ctor source<T, A>(t: thread_id_t, p: *Vec<T, A>)() = plain::<T, A, Vec<T, A>>(t, p);
pred<'b, T, A> <Access<'b, T, A>>.own(t, v) = full_borrow('b, source(t, v.ptr));

lem Access_own_mono<'b0, 'b1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Access_own::<'b0, T, A>(?t, ?v) &*& lifetime_inclusion('b1, 'b0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& Access_own::<'b1, T, A>(t, Access::<'b1, T, A> { ptr: v.ptr as *_ });
{
    open Access_own::<'b0, T, A>(t, v);
    full_borrow_mono('b0, 'b1, source(t, v.ptr));
    close Access_own::<'b1, T, A>(t, Access::<'b1, T, A> { ptr: v.ptr as *_ });
}
@*/

// Move both pending arguments when casting the pointer. The sole call
// instantiates X and Y with exactly the same Vec type. The cast alone
// grants no access to the pointee.
unsafe fn recast<X, Y, T>(x: *mut X, a: T, b: T) -> (*mut Y, T, T)
//@ req true;
//@ ens result.0 == x as *Y &*& result.1 == a &*& result.2 == b &*& exists(running);
//@ on_unwind_ens false;
{
    //@ close exists(running);
    (x as *mut Y, a, b)
}

// The call to drop can unwind after run has restored both fractions.
// Move the answer into a temporary before switching the cleanup flag.
// It contains None on either exit from the call.
fn discard<U>(a: U)
//@ req thread_token(currentThread) &*& exists(running) &*& <U>.own(currentThread, a);
//@ ens thread_token(currentThread) &*& exists(dropping);
//@ on_unwind_ens thread_token(currentThread) &*& exists(dropping);
/*@
safety_proof {
    close exists(running);
    let outcome = call();
    open exists(dropping);
}
@*/
{
    let mut pending = Some(a);
    //@ open exists(running);
    //@ close exists(dropping);
    //@ close <std::option::Option<U>>.own(currentThread, std::option::Option::None);
    core::mem::drop(pending.take().unwrap());
}

// SAFETY: p must give unique access to the real Vec with its ordinary
// elements and spare storage. The prototype supplies a fraction of a
// lifetime covered by A. The body gets two fractions from its proof.
unsafe fn lend<'a, T, A: Allocator + 'a, V>(p: *mut V, value: T, replacement: T)
/*@
req thread_token(?t) &*& t == currentThread &*&
    contents::<T, A>(t, p as *Vec<T, A>)() &*&
    [?q]lifetime_token('a) &*& [?part]lifetime_token(lft_of_type::<A>()) &*&
    <T>.own(t, value) &*& <T>.own(t, replacement);
@*/
/*@
ens thread_token(currentThread) &*& contents::<T, A>(t, p as *Vec<T, A>)() &*&
    [q]lifetime_token('a) &*& [part]lifetime_token(lft_of_type::<A>()) &*& exists(dropping);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& exists::<phase>(?state) &*&
    if state == dropping {
        contents::<T, A>(t, p as *Vec<T, A>)() &*&
        [q]lifetime_token('a) &*& [part]lifetime_token(lft_of_type::<A>())
    } else {
        FAILURE
    };
@*/
/*@
safety_proof {
    let t = currentThread;
    let x = p as *Vec<T, A>;
    open plain::<T, A, V>(t, p);
    open ordinary(t, *x);
    close contents::<T, A>(t, x)();
    // Keep one quarter for the parent. Trade only the other quarter.
    let part = lifetime_token_trade('a, 1/4, lft_of_type::<A>());
    let outcome = call();
    match outcome {
        returning(r) => { open exists(dropping); }
        unwinding => {
            open exists(?state);
            if state != dropping { recover(t, x, part, 'a, 1/4); }
        }
    }
    lifetime_token_trade_back(part, lft_of_type::<A>());
    open contents::<T, A>(t, x)();
    close ordinary(t, *x);
    close plain::<T, A, V>(t, p);
}
@*/
{
    // SAFETY: recast moves the owned inputs without dereferencing p.
    let (ptr, first, second): (*mut Vec<T, A>, T, T) =
        unsafe { recast/*@::<V, Vec<T, A>, T>@*/(p, value, replacement) };
    // SAFETY: contents gives the typed header at this exact address.
    let x = unsafe { &mut *ptr };
    let a = run/*@::<T, A, 'a>@*/(x, first, second);
    discard(a)
}

// CALLER
// The functional contract receives only ordinary permissions. The
// scoped prototype frames its stored token through this entire call.
fn borrow_once<'b, T, A: Allocator>(x: &'b mut Vec<T, A>, value: T, replacement: T)
/*@
req thread_token(currentThread) &*& plain::<T, A, Vec<T, A>>(currentThread, x) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& plain::<T, A, Vec<T, A>>(currentThread, x);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& plain::<T, A, Vec<T, A>>(currentThread, x);
@*/
/*@
safety_proof {
    let receiver = vec::Vec_full_borrow_content::<T, A>(_t, x);
    open_full_borrow(_q_b, 'b, receiver);
    open vec::Vec_full_borrow_content::<T, A>(_t, x)();
    open <vec::Vec<T, A>>.own(_t, ?v0);
    open_points_to(&(*x).buf);
    close_points_to(x);
    close ordinary(_t, v0);
    close plain::<T, A, Vec<T, A>>(_t, x);
    let outcome = call();
    open plain::<T, A, Vec<T, A>>(_t, x);
    open ordinary(_t, *x);
    close <vec::Vec<T, A>>.own(_t, *x);
    open_points_to(x);
    close_points_to(&(*x).buf);
    close vec::Vec_full_borrow_content::<T, A>(_t, x)();
    close_full_borrow(receiver);
    leak full_borrow('b, receiver);
}
@*/
{
    let mut input = Some(Returned { original: value, popped: replacement });
    {
        //@ let_lft 'a = func_lft;
        //@ close <std::option::Option<returned::Returned<T, T>>>.own(currentThread, Option::None);
        let pair = input.take().unwrap();
        // SAFETY: V is the original vector type. The lifetime is local
        // to this call. The same permission comes back on both exits.
        unsafe { lend::<'_, T, A, _>/*@::<'a, T, A, Vec<T, A>>@*/(x, pair.original, pair.popped) };
    }
}

// This safe prototype starts with an ordinary closed borrow. If the
// first call unwinds, the compiler drops d and c while still owned.
fn twice<'b, T, A: Allocator>(view: Access<'b, T, A>, a: T, b: T, c: T, d: T)
/*@
req thread_token(?t) &*& t == currentThread &*&
    plain::<T, A, Vec<T, A>>(t, view.ptr) &*&
    <T>.own(t, a) &*& <T>.own(t, b) &*& <T>.own(t, c) &*& <T>.own(t, d);
@*/
//@ ens thread_token(currentThread) &*& plain::<T, A, Vec<T, A>>(t, view.ptr);
//@ on_unwind_ens thread_token(currentThread) &*& plain::<T, A, Vec<T, A>>(t, view.ptr);
/*@
safety_proof {
    open <Access<'b, T, A>>.own(_t, view);
    let receiver = source(_t, view.ptr);
    open_full_borrow(_q_b, 'b, receiver);
    open source::<T, A>(_t, view.ptr)();
    let outcome = call();
    close source::<T, A>(_t, view.ptr)();
    close_full_borrow(receiver);
    leak full_borrow('b, receiver);
}
@*/
{
    let x = view.ptr;
    borrow_once/*@::<T, A, 'b>@*/(x, a, b);
    borrow_once/*@::<T, A, 'b>@*/(x, c, d)
}
