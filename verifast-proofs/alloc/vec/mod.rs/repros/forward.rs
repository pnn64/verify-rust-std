// Temporary module for the scoped public methods. The ordinary vector
// permissions and both unwind clauses come from the closed borrow proof.
// The caller follows the borrowing rules in reborrow.rs (LICENSE-VeriFast).
use crate::alloc::Allocator;
use crate::vec::Vec;
use crate::returned::Returned;
//@ use std::option::Option;
//@ use std::result::Result;
//@ use vec::Vec;

/*@
CONTENTS
@*/

// Return the actual reference for the entire input lifetime. The driver
// inserts the same contract and prototype proof as for public push.
fn forward<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T) -> Result<&'a mut T, T>
// CONTRACT
{
    x.push_within_capacity/*@::<T, A, 'a>@*/(value)
}

// The result wrapper names the return type in the external specification.
pub struct Answer<T> {
    pub pair: Returned<T, Option<T>>,
}

/*@
// The parent lifetime and the allocator type lifetime may differ.
// Recover both original fractions after ending the same child.
lem finish<T, A>(t: thread_id_t, x: *Vec<T, A>, k: lifetime_t, part: real, parent: lifetime_t, q: real)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, lifetime_token_(q, parent)) &*&
        lifetime_inclusion(k, parent) == true &*&
        borrow_end_token(k, sep(contents::<T, A>(t, x), lifetime_token_(part, lft_of_type::<A>())));
    ens [q]lifetime_token(parent) &*& contents::<T, A>(t, x)() &*& [part]lifetime_token(lft_of_type::<A>());
{
    end_lifetime(k);
    borrow_end(k, lifetime_token_(q, parent));
    open lifetime_token_(q, parent)();
    let receiver = contents::<T, A>(t, x);
    let guard = lifetime_token_(part, lft_of_type::<A>());
    borrow_end(k, sep(receiver, guard));
    open sep(receiver, guard)();
    open lifetime_token_(part, lft_of_type::<A>())();
}

// If push unwound, let_lft already returned the reserved half.
// Pop runs only after the parent and allocator tokens are back.
lem recover<T, A>(t: thread_id_t, x: *Vec<T, A>, part: real, parent: lifetime_t, q: real)
    nonghost_callers_only
    req FAILURE
    ens [q]lifetime_token(parent) &*& contents::<T, A>(t, x)() &*& [part]lifetime_token(lft_of_type::<A>());
{
    if h == 1 {
        assert close_full_borrow_token_strong_(?k, contents::<T, A>(t, x), 1/2);
        vec::unwind_push(t, x, k, 1/2);
        finish(t, x, k, part, parent, q);
    } else {
        vec::unwind_pop(t, x);
    }
}
@*/

pub fn run<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T) -> Answer<T>
/*@
req thread_token(?t) &*& t == currentThread &*& contents::<T, A>(t, x)() &*&
    [?q]lifetime_token('a) &*& [?part]lifetime_token(lft_of_type::<A>()) &*&
    <T>.own(t, value) &*& <T>.own(t, replacement);
@*/
/*@
ens thread_token(currentThread) &*& contents::<T, A>(t, x)() &*&
    [q]lifetime_token('a) &*& [part]lifetime_token(lft_of_type::<A>()) &*&
    <slot::Answer<T>>.own(t, result);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    UNWIND
@*/
/*@
safety_proof {
    let receiver = vec::Vec_full_borrow_content::<T, A>(_t, x);
    open_full_borrow(_q_a/2, 'a, receiver);
    open vec::Vec_full_borrow_content::<T, A>(_t, x)();
    open <vec::Vec<T, A>>.own(_t, ?v0);
    open_points_to(&(*x).buf);
    close_points_to(x);
    close contents::<T, A>(_t, x)();
    assert [?part]lifetime_token(lft_of_type::<A>());
    let outcome = call();
    match outcome {
        returning(r) => {}
        unwinding => { recover(_t, x, part, 'a, _q_a/2); }
    }
    open contents::<T, A>(_t, x)();
    close <vec::Vec<T, A>>.own(_t, *x);
    open_points_to(x);
    close_points_to(&(*x).buf);
    close vec::Vec_full_borrow_content::<T, A>(_t, x)();
    close_full_borrow(receiver);
    leak full_borrow('a, receiver);
}
@*/
{
    // Values cross the ghost lifetime block in Options. Each unwrap
    // consumes a known Some and leaves None for the cleanup paths.
    let mut input = Some(value);
    // Lend a fraction of the parent token so the child fits in 'a.
    //@ let k = begin_lifetime();
    //@ close lifetime_token_(q, 'a)();
    //@ borrow(k, lifetime_token_(q, 'a));
    //@ full_borrow_into_frac(k, lifetime_token_(q, 'a));
    //@ frac_borrow_lft_incl(k, q, 'a);
    //@ assert lifetime_inclusion(k, 'a) == true;
    // The callee gets a closed borrow. The end token identifies the
    // exact fraction to recover, even after a replacement.
    //@ let receiver = contents::<T, A>(t, x);
    //@ let guard = lifetime_token_(part, lft_of_type::<A>());
    //@ close lifetime_token_(part, lft_of_type::<A>())();
    //@ close sep(receiver, guard)();
    //@ borrow(k, sep(receiver, guard));
    //@ close exists(part);
    // The Err branch keeps both values and does not pop. On success
    // the reference is usable immediately after forward returns.
    let mut output;
    let mut unused;
    {
        //@ let_lft 'child = k;
        //@ close <std::option::Option<T>>.own(t, Option::None);
        match forward/*@::<T, A, 'child>@*/(x, input.take().unwrap()) {
            Err(original) => {
                unused = Some(replacement);
                output = Some(original);
            }
            Ok(slot) => {
                //@ let cell = <T>.full_borrow_content(t, slot);
                //@ open_full_borrow(1/2, k, cell);
                //@ open_full_borrow_content(t, slot);
                let original = core::mem::replace(slot, replacement);
                //@ close_full_borrow_content(t, slot);
                //@ close_full_borrow(cell);
                //@ leak full_borrow(k, cell);
                unused = None;
                output = Some(original);
            }
        }
    }
    //@ finish(t, x, k, part, 'a, q);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    let original = output.take().unwrap();
    //@ close <std::option::Option<T>>.own(t, Option::None);
    let popped = match unused.take() {
        None => x.pop(),
        Some(replacement) => {
            //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
            Some(replacement)
        }
    };
    let pair = Returned { original, popped };
    //@ close <returned::Returned<T, std::option::Option<T>>>.own(t, pair);
    //@ close <slot::Answer<T>>.own(t, Answer::<T> { pair: pair });
    Answer { pair }
}

// Adapt the three checked clauses of run to the ordinary caller. The
// driver exports only the opposite sides of enter, success and failure.
/*@
pred ordinary<T, A>(t: thread_id_t, v: Vec<T, A>) =
    ORDINARY

// Borrow half the call token in two trades. Keep both receipts.
pred trades<T, A>(x: *Vec<T, A>, call: lifetime_t, parent: lifetime_t, q: real, part: real) =
    close_lifetime_trade_token(q, parent, 1/4, call) &*&
    close_lifetime_trade_token(part, lft_of_type::<A>(), 1/4, call);

lem enter<'a, T, A>(t: thread_id_t, x: *Vec<T, A>, value: T, replacement: T)
    nonghost_callers_only
    req [1/2]lifetime_token(?call) &*& lifetime_inclusion(call, 'a) == true &*&
        lifetime_inclusion(call, lft_of_type::<A>()) == true &*&
        thread_token(t) &*& *x |-> ?v &*& ordinary(t, v) &*&
        <T>.own(t, value) &*& <T>.own(t, replacement);
    ens INTERNAL_PRE &*& trades(x, call, 'a, q, part);
{
    open ordinary(t, v);
    close contents::<T, A>(t, x)();
    let a = lifetime_token_trade(call, 1/4, 'a);
    let b = lifetime_token_trade(call, 1/4, lft_of_type::<A>());
    close trades(x, call, 'a, a, b);
}

lem repay<T, A>(t: thread_id_t, x: *Vec<T, A>, call: lifetime_t, parent: lifetime_t, q: real, part: real)
    nonghost_callers_only
    req trades(x, call, parent, q, part) &*& [q]lifetime_token(parent) &*&
        [part]lifetime_token(lft_of_type::<A>()) &*& contents::<T, A>(t, x)();
    ens [1/2]lifetime_token(call) &*& *x |-> ?after &*& ordinary(t, after);
{
    open trades(x, call, parent, q, part);
    lifetime_token_trade_back(part, lft_of_type::<A>());
    lifetime_token_trade_back(q, parent);
    open contents::<T, A>(t, x)();
    close ordinary(t, *x);
}

lem success<'a, T, A>(t: thread_id_t, x: *Vec<T, A>, call: lifetime_t, q: real, part: real, out: Answer<T>)
    nonghost_callers_only
    req trades(x, call, 'a, q, part) &*& INTERNAL_POST
    ens [1/2]lifetime_token(call) &*& thread_token(t) &*& *x |-> ?after &*& ordinary(t, after) &*&
        <slot::Answer<T>>.own(t, out);
{
    repay(t, x, call, 'a, q, part);
}

lem failure<'a, T, A>(t: thread_id_t, x: *Vec<T, A>, call: lifetime_t, q: real, part: real)
    nonghost_callers_only
    req trades(x, call, 'a, q, part) &*& INTERNAL_UNWIND
    ens [1/2]lifetime_token(call) &*& thread_token(t) &*& *x |-> ?after &*& ordinary(t, after);
{
    recover(t, x, part, 'a, q);
    repay(t, x, call, 'a, q, part);
}
@*/
