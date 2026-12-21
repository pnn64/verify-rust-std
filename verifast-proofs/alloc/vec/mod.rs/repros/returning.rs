// Test-only adapter for the indexed client. See LICENSE-VeriFast for
// the underlying vector proof. The driver verifies the prototype against
// this implementation before checking the callers against the prototype.
use crate::returned::Returned;

// The only caller sets both pointer types to the same Vec. Keep the
// erased lifetime explicit in the ghost arguments. Moving both inputs
// with the pointer avoids leaving pending drops across the conversion.
unsafe fn recast<X, Y, T>(x: *mut X, a: T, b: T) -> (*mut Y, T, T)
//@ req true;
//@ ens result.0 == x as *Y &*& result.1 == a &*& result.2 == b;
//@ on_unwind_ens false;
{
    (x as *mut Y, a, b)
}

/*@
// These two conversions will both be the identity. Keeping the type
// parameter V in the prototype lets Rust free the local as a single value.
lem_type transfer(before: pred(*u8), after: pred(*u8)) = lem(p: *u8);
    req before(p);
    ens after(p);

pred_ctor ready_owner<V>(t: thread_id_t)(p: *u8) =
    *(p as *V) |-> ?v &*& <V>.own(t, v);

pred ready<'r, T, A, V>(t: thread_id_t) =
    is_transfer(_, ready_owner::<V>(t), ready_owner::<Vec<'r, T, A>>(t)) &*&
    is_transfer(_, ready_owner::<Vec<'r, T, A>>(t), ready_owner::<V>(t));
@*/

// Check the possible panic and the corresponding drop of original here.
// The round trip proves Some on every normal return, including full Vec.
unsafe fn unpack<T>(original: T, popped: Option<T>) -> (T, T)
/*@
req thread_token(currentThread) &*& <T>.own(currentThread, original) &*&
    match popped { Option::Some(v) => <T>.own(currentThread, v), Option::None => true };
@*/
/*@
ens thread_token(currentThread) &*& result.0 == original &*& popped == Option::Some(result.1) &*&
    <T>.own(currentThread, result.0) &*& <T>.own(currentThread, result.1);
@*/
//@ on_unwind_ens thread_token(currentThread) &*& popped == Option::None;
{
    let second = popped.unwrap();
    (original, second)
}

// SAFETY: p must give unique access to the indexed vector and both
// arguments must be owned. The safe Rust caller supplies a real Vec.
unsafe fn route<'r, T, A: Allocator + 'r, V>(p: *mut V, value: T, replacement: T) -> (T, T)
// ROUND_TRIP_CONTRACT
/*@
safety_proof {
    let t = currentThread;
    open ready::<'r, T, A, V>(t);
    let from = ready_owner::<V>(t);
    let to = ready_owner::<Vec<'r, T, A>>(t);
    assert is_transfer(?enter, from, to);
    assert is_transfer(?restore, to, from);
    let x = p as *Vec<'r, T, A>;
    close ready_owner::<V>(t)(p as *u8);
    enter(p as *u8);
    open ready_owner::<Vec<'r, T, A>>(t)(p as *u8);
    open <indexed::Vec<'r, T, A>>.own(t, ?init);
    open Vec(t, init, ?aid, ?base, ?capacity, ?size);
    close Vec(t, init, aid, base, capacity, size);
    assert array_at_lft(aid.lft, base, size, ?orig);
    assert array_at_lft_(aid.lft, base + size, capacity - size, ?free);
    let outcome = call();
    match outcome {
        returning(pair) => {}
        unwinding => {
            close failed::<'r, T, A>(t, x, init, aid, base, capacity, size, orig, free, replacement);
            recover::<'r, T, A>(t, x);
        }
    }
    assert *x |-> ?last;
    assert last.buf == init.buf && last.len == size;
    assert Vec(t, last, aid, base, capacity, size);
    assert array_at_lft(aid.lft, base, size, orig);
    assert foreach(orig, own(t));
    close <indexed::Vec<'r, T, A>>.own(t, last);
    close ready_owner::<Vec<'r, T, A>>(t)(p as *u8);
    restore(p as *u8);
    open ready_owner::<V>(t)(p as *u8);
    leak is_transfer(enter, from, to);
    leak is_transfer(restore, to, from);
}
@*/
{
    let (ptr, first, second): (*mut Vec<'r, T, A>, T, T) =
        unsafe { recast/*@::<V, Vec<'r, T, A>, T>@*/(p, value, replacement) };
    // SAFETY: recast preserves the address. The functional contract
    // provides the whole, exclusively owned Vec at precisely this pointer.
    let x = unsafe { &mut *ptr };
    let items = crate::indexed_client::round_trip/*@::<T, A, 'r, 'r>@*/(x, first, second);
    // SAFETY: both returned values are owned by this call.
    unsafe { unpack(items.original, items.popped) }
}

// CALLERS

// V is the indexed Vec at the only call site. Rust implicitly drops x
// on a route unwind. On normal return it must drop x before we can
// give back either result. Both values need cleanup if that drop panics.
unsafe fn execute<'r, T, A: Allocator + 'r, V>(mut x: V, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& ready::<'r, T, A, V>(currentThread) &*&
    <V>.own(currentThread, x) &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    // SAFETY: ready proves the two typed conversions for &mut x.
    let (original, popped) = unsafe { route::<'r, T, A, _>/*@::<'r, T, A, V>@*/(&mut x, value, replacement) };
    core::mem::drop(x);
    Returned { original, popped: Some(popped) }
}

fn owned<'r, T, A: Allocator + 'r>(x: Vec<'r, T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& ready::<'r, T, A, Vec<'r, T, A>>(currentThread) &*&
    <indexed::Vec<'r, T, A>>.own(currentThread, x) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
/*@
safety_proof {
    let body = ready_owner::<Vec<'r, T, A>>(_t);
    produce_lem_ptr_chunk transfer(body, body)(q) {};
    produce_lem_ptr_chunk transfer(body, body)(q) {};
    close ready::<'r, T, A, Vec<'r, T, A>>(_t);
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <std::option::Option<T>>.own(_t, pair.popped);
            close <returned::Returned<T, std::option::Option<T>>>.own(_t, pair);
        }
        unwinding => {}
    }
}
@*/
{
    // SAFETY: V is exactly the type of x. The prototype proves both
    // identity conversions without any evidence from a safe caller.
    unsafe { execute::<'r, T, A, _>/*@::<'r, T, A, Vec<'r, T, A>>@*/(x, value, replacement) }
}

unsafe fn construct<'r, T, A: Allocator + 'r>(buf: RawVec<T, A>, len: usize, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    parts(currentThread, buf, len) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
//@ on_unwind_ens thread_token(currentThread);
{
    // SAFETY: parts includes the prefix, its element ownership, the
    // length bound and the entire spare range in this allocation.
    let x = unsafe { assemble/*@::<'r, T, A>@*/(buf, len) };
    owned::<'r, T, A>/*@::<'r, T, A>@*/(x, value, replacement)
}

pub struct Parts<B, T> {
    pub buf: B,
    pub len: usize,
    pub value: T,
    pub replacement: T,
}

unsafe fn scoped_use<T, A: Allocator>(input: &mut Option<Parts<RawVec<T, A>, T>>)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& *input |-> Option::Some(?v) &*&
    parts(currentThread, v.buf, v.len) &*&
    <T>.own(currentThread, v.value) &*& <T>.own(currentThread, v.replacement);
@*/
/*@
ens thread_token(currentThread) &*& *input |-> Option::None &*&
    <T>.own(currentThread, v.value) &*& <T>.own(currentThread, v.replacement) &*&
    result.original == v.value &*& result.popped == Option::Some(v.replacement);
@*/
//@ on_unwind_ens thread_token(currentThread) &*& *input |-> Option::None;
{
    // Keep an empty output in scope across the local lifetime. The
    // second empty option is the one left behind by out.take().
    let mut out = None;
    //@ close <std::option::Option<returned::Returned<T, std::option::Option<T>>>>.own(currentThread, Option::None);
    {
        //@ let_lft 'r = func_lft;
        let Parts { buf, len, value, replacement } = input.take().unwrap();
        // SAFETY: take moved those exact initialized parts out once.
        out = Some(unsafe { construct/*@::<'r, T, A>@*/(buf, len, value, replacement) });
    }
    //@ close <std::option::Option<returned::Returned<T, std::option::Option<T>>>>.own(currentThread, Option::None);
    out.take().unwrap()
}
