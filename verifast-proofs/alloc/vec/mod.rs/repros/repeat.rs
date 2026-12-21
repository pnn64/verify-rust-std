// Repeated use of the reference produced by the real push body.
// Both the closed-loan and exact-value clients share the functions
// below and Slot from deferred.rs. See LICENSE-VeriFast.
//
// 'a is the lifetime of the underlying loan. Each change uses storage
// only for the duration of this call, including when T has zero size.
fn change_value<'a, 'b, T, A>(s: &'b mut Slot<'a, T, A>, value: T, discard: bool) -> Option<T>
/*@
req thread_token(currentThread) &*& (*s).ptr |-> ?p &*& points_to_at_lft(?storage, p, ?old) &*&
    lifetime_inclusion(lft_of_type::<A>(), storage) == true &*&
    <T>.own(currentThread, old) &*& <T>.own(currentThread, value);
@*/
/*@
ens thread_token(currentThread) &*& (*s).ptr |-> p &*& points_to_at_lft(storage, p, value) &*&
    <T>.own(currentThread, value) &*& <std::option::Option<T>>.own(currentThread, result) &*&
    result == (if discard { Option::None } else { Option::Some(old) });
@*/
//@ on_unwind_ens discard == true &*& thread_token(currentThread) &*& (*s).ptr |-> p &*& points_to_at_lft(storage, p, value) &*& <T>.own(currentThread, value);
/*@
safety_proof {
    let outer = Slot_full_borrow_content::<'a, T, A>(_t, s);
    open_full_borrow(_q_b, 'b, outer);
    open Slot_full_borrow_content::<'a, T, A>(_t, s)();
    open Slot_own::<'a, T, A>(_t, ?view);
    open delayed::<T, A>(_t, 'a, view.ptr);
    open exists(?storage);
    let cell = full_borrow_content_at_lft(storage, _t, view.ptr);
    open_full_borrow(_q_a, 'a, cell);
    open full_borrow_content_at_lft::<T>(storage, _t, view.ptr)();
    let _outcome = call();
    close full_borrow_content_at_lft::<T>(storage, _t, view.ptr)();
    close_full_borrow(cell);
    close exists(storage);
    close delayed::<T, A>(_t, 'a, view.ptr);
    close Slot_own::<'a, T, A>(_t, view);
    close Slot_full_borrow_content::<'a, T, A>(_t, s)();
    close_full_borrow(outer);
    leak full_borrow('b, outer);
}
@*/
{
    let mut input = Some(value);
    //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), storage);
    //@ let q = lifetime_token_trade(func_lft, 1/2, storage);
    //@ open_points_to_at_lft(p, q);
    //@ close <std::option::Option<T>>.own(currentThread, Option::None);
    // Empty both move buffers before their implicit drops. In particular,
    // a panic in the explicit drop below cannot drop the old value twice.
    let mut previous = Some(core::mem::replace(s.ptr, input.take().unwrap()));
    //@ close_points_to_at_lft(p);
    //@ lifetime_token_trade_back(q, storage);
    //@ close <std::option::Option<T>>.own(currentThread, Option::None);
    if discard {
        core::mem::drop(previous.take().unwrap());
        //@ close <std::option::Option<T>>.own(currentThread, Option::None);
        None
    } else {
        //@ close <std::option::Option<T>>.own(currentThread, Option::Some(old));
        previous.take()
    }
}

// Each iteration exchanges the two owners. The parity of the number
// of completed exchanges determines which one is in the array. Only
// the optional final drop can unwind. The lender retains the slot.
fn repeat_replace<'a, 'b, T, A>(s: &'b mut Slot<'a, T, A>, value: T, count: usize, discard: bool) -> Option<T>
/*@
req thread_token(currentThread) &*& (*s).ptr |-> ?p &*& points_to_at_lft(?storage, p, ?old) &*&
    lifetime_inclusion(lft_of_type::<A>(), storage) == true &*&
    <T>.own(currentThread, old) &*& <T>.own(currentThread, value);
@*/
/*@
ens thread_token(currentThread) &*& (*s).ptr |-> p &*& points_to_at_lft(storage, p, if count % 2 == 0 { old } else { value }) &*&
    <T>.own(currentThread, if count % 2 == 0 { old } else { value }) &*& <std::option::Option<T>>.own(currentThread, result) &*&
    result == (if discard { Option::None } else { Option::Some(if count % 2 == 0 { value } else { old }) });
@*/
//@ on_unwind_ens discard == true &*& thread_token(currentThread) &*& (*s).ptr |-> p &*& points_to_at_lft(storage, p, if count % 2 == 0 { old } else { value }) &*& <T>.own(currentThread, if count % 2 == 0 { old } else { value });
/*@
safety_proof {
    let outer = Slot_full_borrow_content::<'a, T, A>(_t, s);
    open_full_borrow(_q_b, 'b, outer);
    open Slot_full_borrow_content::<'a, T, A>(_t, s)();
    open Slot_own::<'a, T, A>(_t, ?view);
    open delayed::<T, A>(_t, 'a, view.ptr);
    open exists(?storage);
    let cell = full_borrow_content_at_lft(storage, _t, view.ptr);
    open_full_borrow(_q_a, 'a, cell);
    open full_borrow_content_at_lft::<T>(storage, _t, view.ptr)();
    let _outcome = call();
    close full_borrow_content_at_lft::<T>(storage, _t, view.ptr)();
    close_full_borrow(cell);
    close exists(storage);
    close delayed::<T, A>(_t, 'a, view.ptr);
    close Slot_own::<'a, T, A>(_t, view);
    close Slot_full_borrow_content::<'a, T, A>(_t, s)();
    close_full_borrow(outer);
    leak full_borrow('b, outer);
}
@*/
{
    let mut pending = Some(value);
    let mut left = count;
    //@ div_rem_nonneg_unique(count - left, 2, 0, 0);
    //@ assert (count - left) % 2 == 0;
    loop {
        /*@
        inv thread_token(currentThread) &*& (*s).ptr |-> p &*& left <= count &*&
            points_to_at_lft(storage, p, ?inside) &*& <T>.own(currentThread, inside) &*&
            pending |-> Option::Some(?outside) &*& <T>.own(currentThread, outside) &*&
            if (count - left) % 2 == 0 { inside == old &*& outside == value }
            else { inside == value &*& outside == old };
        @*/
        if left == 0 {
            break;
        }
        //@ let n = count - left;
        //@ div_rem_nonneg(n, 2);
        /*@
        if n % 2 < 1 {
            assert n % 2 == 0;
            div_rem_nonneg_unique(n + 1, 2, n / 2, 1);
        } else {
            assert n % 2 == 1;
            div_rem_nonneg_unique(n + 1, 2, n / 2 + 1, 0);
        }
        @*/
        //@ close <std::option::Option<T>>.own(currentThread, Option::None);
        pending = change_value/*@::<T, A, 'a, 'b>@*/(s, pending.take().unwrap(), false);
        //@ open <std::option::Option<T>>.own(currentThread, Option::Some(inside));
        left -= 1;
        //@ assert (count - left) % 2 == (if n % 2 == 0 { 1 } else { 0 });
    }
    //@ close <std::option::Option<T>>.own(currentThread, Option::None);
    if discard {
        core::mem::drop(pending.take().unwrap());
        //@ close <std::option::Option<T>>.own(currentThread, Option::None);
        None
    } else {
        //@ close <std::option::Option<T>>.own(currentThread, Option::Some(outside));
        pending.take()
    }
}

// Keep the exact returned reference in a transparent handle. Covering
// each use with its own call lifetime avoids an allocator premise here.
fn acquire<'a, T, A: Allocator>(view: Loan<'a, T, A>, value: T)
    -> Result<Slot<'a, T, A>, T>
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?q]lifetime_token('a) &*& full_borrow('a, contents::<T, A>(t, view.ptr)) &*&
    <T>.own(t, value);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    match result {
        Result::Ok(s) => <Slot<'a, T, A>>.own(t, s),
        Result::Err(item) => item == value &*& <T>.own(t, item)
    };
@*/
/*@
// PUSH_LOAN
@*/
/*@
safety_proof {
    open <Loan<'a, T, A>>.own(_t, view);
    let outcome = call();
    match outcome {
        returning(r) => {
            close <std::result::Result<Slot<'a, T, A>, T>>.own(_t, r);
        }
        unwinding => { vec::unwind_push(_t, view.ptr, 'a, _q_a); }
    }
}
@*/
{
    let x = view.ptr;
    match unsafe { x.vf_push_within_capacity(value) } {
        Err(original) => Err(original),
        Ok(ptr) => {
            let slot = Slot { ptr, marker: PhantomData, elem: PhantomData };
            //@ open vec::held::<T, A>('a, t, ptr);
            //@ close delayed::<T, A>(t, 'a, ptr);
            //@ close Slot_own::<'a, T, A>(t, slot);
            Ok(slot)
        }
    }
}

// EXCHANGE_BRANCH
    // A successful acquisition suspends access to the header. This path
    // returns both values to the lender, so neither helper drops the result.
    if via_slot {
        let mut supplied = Some(value);
        let mut pending = Some(replacement);
        //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
        //@ close <std::option::Option<T>>.own(t, Option::None);
        return match acquire/*@::<T, A, 'a>@*/(view, supplied.take().unwrap()) {
            Err(original) => Returned { original, popped: pending },
            Ok(mut kept) => {
                //@ open <std::option::Option<T>>.own(t, Option::Some(replacement));
                //@ open Slot_own::<'a, T, A>(t, ?view_slot);
                //@ open delayed::<T, A>(t, 'a, view_slot.ptr);
                //@ open exists(?storage);
                //@ let borrowed = full_borrow_content_at_lft(storage, t, view_slot.ptr);
                //@ open_full_borrow(q, 'a, borrowed);
                //@ open full_borrow_content_at_lft::<T>(storage, t, view_slot.ptr)();
                let dest = &mut kept;
                //@ open_points_to(dest);
                //@ close <std::option::Option<T>>.own(t, Option::None);
                pending = repeat_replace/*@::<T, A, 'a, 'a>@*/(dest, pending.take().unwrap(), count, false);
                //@ assert <std::option::Option<T>>.own(t, Option::Some(?other));
                //@ open <std::option::Option<T>>.own(t, Option::Some(other));
                //@ close_points_to(dest);
                //@ close full_borrow_content_at_lft::<T>(storage, t, view_slot.ptr)();
                //@ close_full_borrow(borrowed);
                //@ leak full_borrow('a, borrowed);
                // One empty option for the drained local, one for the returned pair.
                //@ close <std::option::Option<T>>.own(t, Option::None);
                //@ close <std::option::Option<T>>.own(t, Option::None);
                Returned { original: pending.take().unwrap(), popped: None }
            }
        };
    }

// EXACT_ADAPTER
// This adapter names the lifetime of the reference produced by push.
// Its caller supplies just the borrowed slot and the allocation bound.
unsafe fn update_slot<'a, T, A>(ptr: &'a mut T, value: T, count: usize, discard: bool) -> Option<T>
// UPDATE_CONTRACT
{
    let mut pending = Some(value);
    let mut kept: Slot<'a, T, A> = Slot { ptr, marker: PhantomData, elem: PhantomData };
    let dest = &mut kept;
    //@ open_points_to(dest);
    //@ close <std::option::Option<T>>.own(currentThread, Option::None);
    let result = repeat_replace/*@::<T, A, 'a, 'a>@*/(dest, pending.take().unwrap(), count, discard);
    //@ close_points_to(dest);
    result
}
