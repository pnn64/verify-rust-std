// Appended to loans.rs for normal-return clients in the abort proof.
use crate::returned::Returned;

unsafe fn from_borrow<'a, T, A: Allocator>(x: &'a mut Vec<T, A>) -> Loan<'a, T, A>
//@ req exists::<lifetime_t>(?r) &*& full_borrow('a, contents(currentThread, x, r)) &*& (std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, r)) == true;
//@ ens <Loan<'a, T, A>>.own(currentThread, result) &*& result.ptr == x;
//@ on_unwind_ens false;
{
    let loan = Loan { ptr: x, _t: PhantomData, _a: PhantomData };
    //@ close <Loan<'a, T, A>>.own(currentThread, loan);
    loan
}

unsafe fn use_loan<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T) -> Result<&'a mut T, T>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& exists::<lifetime_t>(?r) &*& full_borrow('a, contents(currentThread, x, r)) &*&
    (std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, r)) == true &*& <T>.own(currentThread, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(s) => full_borrow('a, <T>.full_borrow_content(currentThread, s)),
        Result::Err(y) => <T>.own(currentThread, y) &*& y == value
    };
@*/
//@ on_unwind_ens false;
{
    let loan = unsafe { from_borrow/*@::<T, A, 'a>@*/(x) };
    //@ let t = currentThread;
    //@ open <Loan<'a, T, A>>.own(t, loan);
    //@ assert exists::<lifetime_t>(?support);
    //@ open_full_borrow_strong_('a, contents(t, x, support));
    //@ open contents::<T, A>(t, x, support)();
    //@ assert Vec(t, _, ?id, _, _, _);
    //@ if std::mem::size_of::<T>() != 0 { lifetime_inclusion_trans('a, support, id.lft); }
    match loan.push/*@::<'a, T, A>@*/(value) {
        Err(item) => {
            //@ close contents::<T, A>(t, x, support)();
            //@ finish('a, t, x, support);
            Err(item)
        }
        Ok(slot) => Ok(slot)
    }
}

// Name the allocation lifetime directly. The caller retains the right to
// recover the vector, including any replacement made through the result.
unsafe fn storage_loan<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T) -> Result<&'a mut T, T>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    *x |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _) &*& <T>.own(currentThread, value) &*&
    (std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, id.lft)) == true;
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    borrow_end_token('a, contents(currentThread, x, id.lft)) &*&
    match result {
        Result::Ok(s) => full_borrow('a, <T>.full_borrow_content(currentThread, s)),
        Result::Err(y) => <T>.own(currentThread, y) &*& y == value
    };
@*/
//@ on_unwind_ens false;
{
    //@ close contents::<T, A>(currentThread, x, id.lft)();
    //@ borrow('a, contents(currentThread, x, id.lft));
    //@ close exists(id.lft);
    unsafe { use_loan/*@::<T, A, 'a>@*/(x, value) }
}

// Intersect a fresh lifetime with the call. This establishes the required
// inclusion for an arbitrary allocator, even when A contains references.
// The full borrow hides the actual values. clients.rs checks their identities
// independently with the more detailed functional postconditions.
unsafe fn replace_then_pop<T, A: Allocator>(x: &mut Vec<T, A>, value: T, replacement: T)
    -> (T, Option<T>)
//@ req thread_token(currentThread) &*& contents::<T, A>(currentThread, x, lft_of_type::<A>())() &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
//@ ens thread_token(currentThread) &*& contents::<T, A>(currentThread, x, lft_of_type::<A>())() &*& <T>.own(currentThread, result.0) &*& <std::option::Option<T>>.own(currentThread, result.1);
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let local = begin_lifetime();
    //@ let k = lifetime_intersection(func_lft, local);
    //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<A>());
    //@ close_lifetime_intersection_token(1, func_lft, local);
    //@ borrow(k, contents(t, x, lft_of_type::<A>()));
    let original;
    {
        //@ let_lft 'b = k;
        //@ close exists(lft_of_type::<A>());
        match unsafe { use_loan/*@::<T, A, 'b>@*/(x, value) } {
            Err(item) => {
                //@ open_lifetime_intersection_token(1, func_lft, local);
                //@ end_lifetime(local);
                //@ lifetime_intersection_symm(func_lft, local);
                //@ close_lifetime_intersection_dead_token(local, func_lft);
                //@ borrow_end(k, contents(t, x, lft_of_type::<A>()));
                //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
                return (item, Some(replacement));
            }
            Ok(slot) => {
                // Only the loan of the element is available until k ends.
                //@ assert [?f]lifetime_token(k);
                //@ open_full_borrow(f, k, <T>.full_borrow_content(t, slot));
                //@ open_full_borrow_content(t, slot);
                original = core::mem::replace(slot, replacement);
                //@ close_full_borrow_content(t, slot);
                //@ close_full_borrow(<T>.full_borrow_content(t, slot));
                //@ leak full_borrow(k, <T>.full_borrow_content(t, slot));
            }
        }
    }
    //@ open_lifetime_intersection_token(1, func_lft, local);
    //@ end_lifetime(local);
    //@ lifetime_intersection_symm(func_lft, local);
    //@ close_lifetime_intersection_dead_token(local, func_lft);
    //@ borrow_end(k, contents(t, x, lft_of_type::<A>()));
    //@ open contents::<T, A>(t, x, lft_of_type::<A>())();
    let popped = unsafe { x.vf_pop() };
    //@ close contents::<T, A>(t, x, lft_of_type::<A>())();
    //@ close <std::option::Option<T>>.own(t, popped);
    (original, popped)
}

// Take an ordinary vector and lend part of the call's lifetime token.
// No lifetime inclusion is given for k. Retain the end token for the exact
// fraction. Both exits must trade it back.
unsafe fn token_then_pop<T, A: Allocator>(x: &mut Vec<T, A>, value: T, replacement: T)
    -> (T, Option<T>)
//@ req thread_token(currentThread) &*& contents::<T, A>(currentThread, x, lft_of_type::<A>())() &*& <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
//@ ens thread_token(currentThread) &*& contents::<T, A>(currentThread, x, lft_of_type::<A>())() &*& <T>.own(currentThread, result.0) &*& <std::option::Option<T>>.own(currentThread, result.1);
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let k = begin_lifetime();
    //@ let ka = lft_of_type::<A>();
    //@ let q = lifetime_token_trade(func_lft, 1/2, ka);
    //@ close lifetime_token_(q, ka)();
    //@ let bundle = sep(contents(t, x, lft_of_type::<A>()), lifetime_token_(q, ka));
    //@ close sep(contents(t, x, lft_of_type::<A>()), lifetime_token_(q, ka))();
    //@ borrow(k, bundle);
    //@ vec::split_allocator_loan::<A>(k, contents(t, x, lft_of_type::<A>()), q);
    let original;
    {
        //@ let_lft 'b = k;
        //@ close exists(lft_of_type::<A>());
        match unsafe { use_loan/*@::<T, A, 'b>@*/(x, value) } {
            Err(item) => {
                //@ end_lifetime(k);
                //@ borrow_end(k, bundle);
                //@ open sep(contents(t, x, lft_of_type::<A>()), lifetime_token_(q, ka))();
                //@ open lifetime_token_(q, ka)();
                //@ lifetime_token_trade_back(q, ka);
                //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
                return (item, Some(replacement));
            }
            Ok(slot) => {
                //@ assert [?part]lifetime_token(k);
                //@ open_full_borrow(part, k, <T>.full_borrow_content(t, slot));
                //@ open_full_borrow_content(t, slot);
                original = core::mem::replace(slot, replacement);
                //@ close_full_borrow_content(t, slot);
                //@ close_full_borrow(<T>.full_borrow_content(t, slot));
                //@ leak full_borrow(k, <T>.full_borrow_content(t, slot));
            }
        }
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, bundle);
    //@ open sep(contents(t, x, lft_of_type::<A>()), lifetime_token_(q, ka))();
    //@ open lifetime_token_(q, ka)();
    //@ lifetime_token_trade_back(q, ka);
    //@ open contents::<T, A>(t, x, lft_of_type::<A>())();
    let popped = unsafe { x.vf_pop() };
    //@ close contents::<T, A>(t, x, lft_of_type::<A>())();
    //@ close <std::option::Option<T>>.own(t, popped);
    (original, popped)
}

/*@
pred saved_local(k: lifetime_t;) = lifetime_token(k);
@*/

// The caller may have any positive fraction of the parent token.
// Keep the unused part of the fresh token until the slot loan ends.
fn reuse_view<'b, T, A: Allocator>(mut loan: Loan<'b, T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('b) &*& Loan_own::<'b, T, A>(currentThread, loan) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('b) &*& <T>.own(currentThread, result.original) &*&
    <std::option::Option<T>>.own(currentThread, result.popped);
@*/
//@ on_unwind_ens false;
/*@
safety_proof {
    let pair = call();
    close <returned::Returned<T, std::option::Option<T>>>.own(_t, pair);
}
@*/
{
    //@ let t = currentThread;
    //@ let b = 'b;
    let view = &mut loan;
    //@ let local = begin_lifetime();
    //@ let k = lifetime_intersection(b, local);
    //@ lifetime_token_inv(b);
    //@ if q < 1 { close [1 - q]saved_local(local); }
    //@ close_lifetime_intersection_token(q, b, local);
    //@ let parent = Loan_full_borrow_content::<'b, T, A>(t, view);
    //@ open_points_to(view);
    //@ close Loan_full_borrow_content::<'b, T, A>(t, view)();
    //@ borrow(k, parent);
    // let_lft reserves part of the token until this block closes.
    // Move the two possible results out, then recover the view once.
    let status;
    {
        //@ let_lft 'a = k;
        //@ open_view::<'a, 'b, T, A>(t, view);
        //@ assert (*view).ptr |-> ?receiver;
        //@ assert exists::<lifetime_t>(?support);
        //@ open_full_borrow_strong_(k, contents(t, receiver, support));
        //@ open contents::<T, A>(t, receiver, support)();
        //@ assert Vec(t, _, ?id, _, _, _);
        //@ if std::mem::size_of::<T>() != 0 { lifetime_inclusion_trans(k, support, id.lft); }
        status = match view.push_borrowed/*@::<'b, T, A, 'a>@*/(value) {
            Err(item) => {
                //@ close contents::<T, A>(t, receiver, support)();
                //@ finish(k, t, receiver, support);
                Err((item, replacement))
            }
            Ok(slot) => {
                //@ assert [?slot_fraction]lifetime_token(k);
                //@ open_full_borrow(slot_fraction, k, <T>.full_borrow_content(t, slot));
                //@ open_full_borrow_content(t, slot);
                let original = core::mem::replace(slot, replacement);
                //@ close_full_borrow_content(t, slot);
                //@ close_full_borrow(<T>.full_borrow_content(t, slot));
                //@ leak full_borrow(k, <T>.full_borrow_content(t, slot));
                Ok(original)
            }
        };
        //@ close_view::<'b, T, A>(view);
    }
    //@ open_lifetime_intersection_token(q, b, local);
    //@ if q < 1 { open [1 - q]saved_local(local); }
    //@ end_lifetime(local);
    //@ lifetime_intersection_symm(b, local);
    //@ close_lifetime_intersection_dead_token(local, b);
    //@ borrow_end(k, parent);
    //@ open Loan_full_borrow_content::<'b, T, A>(t, view)();
    //@ close_points_to(view);
    //@ assert *view |-> ?v;
    //@ open Loan_own::<'b, T, A>(t, v);
    //@ open exists::<lifetime_t>(?r);
    match status {
        Err((item, spare)) => {
            //@ leak full_borrow(b, contents(t, v.ptr, r));
            //@ close <std::option::Option<T>>.own(t, Option::Some(spare));
            Returned { original: item, popped: Some(spare) }
        }
        Ok(original) => {
            //@ open_full_borrow_strong_(b, contents(t, v.ptr, r));
            //@ open contents::<T, A>(t, v.ptr, r)();
            let popped = loan.pop/*@::<'b, T, A>@*/();
            //@ close contents::<T, A>(t, v.ptr, r)();
            //@ finish(b, t, v.ptr, r);
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original, popped }
        }
    }
}

// Keep the outer lifetime explicit while constructing the typed view.
unsafe fn lend_and_reuse<'b, T, A: Allocator>(x: &'b mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('b) &*& exists::<lifetime_t>(?r) &*& full_borrow('b, contents(currentThread, x, r)) &*&
    (std::mem::size_of::<T>() == 0 || lifetime_inclusion('b, r)) == true &*& <T>.own(currentThread, value) &*&
    <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('b) &*& <T>.own(currentThread, result.original) &*&
    <std::option::Option<T>>.own(currentThread, result.popped);
@*/
//@ on_unwind_ens false;
{
    let loan = unsafe { from_borrow/*@::<T, A, 'b>@*/(x) };
    reuse_view/*@::<T, A, 'b>@*/(loan, value, replacement)
}

// Build an outer Loan from ordinary vector resources. The view itself
// stays borrowed while we change the slot. Consume it only after recovery.
unsafe fn reuse<T, A: Allocator>(x: &mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& contents::<T, A>(currentThread, x, lft_of_type::<A>())() &*& <T>.own(currentThread, value) &*&
    <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& contents::<T, A>(currentThread, x, lft_of_type::<A>())() &*& <T>.own(currentThread,
    result.original) &*& <std::option::Option<T>>.own(currentThread, result.popped);
@*/
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let outer = begin_lifetime();
    //@ let b = lifetime_intersection(func_lft, outer);
    //@ lifetime_inclusion_trans(b, func_lft, lft_of_type::<A>());
    //@ close_lifetime_intersection_token(1, func_lft, outer);
    //@ borrow(b, contents(t, x, lft_of_type::<A>()));
    let pair;
    {
        //@ let_lft 'b = b;
        //@ close exists(lft_of_type::<A>());
        pair = unsafe { lend_and_reuse/*@::<T, A, 'b>@*/(x, value, replacement) };
    }
    //@ open_lifetime_intersection_token(1, func_lft, outer);
    //@ end_lifetime(outer);
    //@ lifetime_intersection_symm(func_lft, outer);
    //@ close_lifetime_intersection_dead_token(outer, func_lft);
    //@ borrow_end(b, contents(t, x, lft_of_type::<A>()));
    pair
}
