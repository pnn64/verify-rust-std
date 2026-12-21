// Direct safe caller for both public methods. Adapted from the reborrow
// pattern in VeriFast 26.10 tests/rust/safe_abstraction/tree.rs and the
// Vec cleanup proofs in this directory (see LICENSE-VeriFast).
use crate::alloc::Allocator;
use crate::vec::Vec;
use crate::returned::Returned;
//@ use std::option::Option;
//@ use vec::{Vec, Vec_full_borrow_content};

/*@
// The caller can lend any positive fraction q. Keep the balance of the
// fresh lifetime separate so that it can be ended after the reborrow.
pred saved(k: lifetime_t;) = lifetime_token(k);

lem end_child(k: lifetime_t, local: lifetime_t, receiver: pred(), q: real)
    nonghost_callers_only
    req end_reborrow_token(lifetime_intersection(k, local), k, receiver) &*&
        [q]lifetime_token(lifetime_intersection(k, local)) &*&
        if q < 1 { [1 - q]saved(local) } else { q == 1 };
    ens [q]lifetime_token(k) &*& full_borrow(k, receiver) &*&
        [_]lifetime_dead_token(lifetime_intersection(k, local));
{
    if q < 1 { open [1 - q]saved(local); }
    open_lifetime_intersection_token(q, k, local);
    end_lifetime(local);
    lifetime_intersection_symm(k, local);
    close_lifetime_intersection_dead_token(local, k);
    end_reborrow(lifetime_intersection(k, local), k, receiver);
}

// Borrow a fraction from this call independently of the Vec invariant.
// Only a client that can end k can recover the token and complete the call.
lem lend_allocator(call_lft: lifetime_t, k: lifetime_t, ka: lifetime_t) -> real
    nonghost_callers_only
    req [1/2]lifetime_token(call_lft) &*& lifetime_inclusion(call_lft, ka) == true;
    ens close_lifetime_trade_token(result, ka, 1/2, call_lft) &*&
        borrow_end_token(k, lifetime_token_(result, ka)) &*& lifetime_inclusion(k, ka) == true;
{
    let part = lifetime_token_trade(call_lft, 1/2, ka);
    close lifetime_token_(part, ka)();
    borrow(k, lifetime_token_(part, ka));
    full_borrow_into_frac(k, lifetime_token_(part, ka));
    frac_borrow_lft_incl(k, part, ka);
    return part;
}

lem recover_allocator(call_lft: lifetime_t, k: lifetime_t, ka: lifetime_t, part: real)
    nonghost_callers_only
    req close_lifetime_trade_token(part, ka, 1/2, call_lft) &*&
        borrow_end_token(k, lifetime_token_(part, ka)) &*& [_]lifetime_dead_token(k);
    ens [1/2]lifetime_token(call_lft);
{
    borrow_end(k, lifetime_token_(part, ka));
    open lifetime_token_(part, ka)();
    lifetime_token_trade_back(part, ka);
}
@*/

// The prototype supplies a full borrow at the caller's lifetime. Only the
// child needs the allocator inclusion. It lasts until end_child.
fn safe_reborrow<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(?t) &*& t == currentThread &*&
    *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
    exists::<lifetime_t>(?local) &*& exists::<real>(?q) &*& 0 < q &*& q <= 1 &*&
    end_reborrow_token(?k, 'a, ?receiver) &*& k == lifetime_intersection('a, local) &*&
    receiver == Vec_full_borrow_content::<T, A>(t, x) &*&
    close_full_borrow_token_strong_(k, receiver, q) &*&
    (if q < 1 { [1 - q]saved(local) } else { true }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    full_borrow('a, Vec_full_borrow_content::<T, A>(currentThread, x)) &*&
    <T>.own(currentThread, result.original) &*& <std::option::Option<T>>.own(currentThread, result.popped);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    Vec::<T, A>(currentThread, ?before, ?old_id, ?base, ?capacity, ?len) &*&
    array_at_lft(old_id.lft, base, len, ?prefix) &*& foreach(prefix, own(currentThread)) &*&
    array_at_lft_(old_id.lft, base + len, capacity - len, _) &*&
    [?h]vec::struct_Vec_padding(?header) &*& [h](*header).len |-> ?length &*&
    ref_readonly_end_token(?vec_r, &(*header).buf, h/2) &*& ref_initialized(vec_r) &*&
    [h/2](*(&(*header).buf) |-> before.buf) &*&
    [h/2]raw_vec::struct_RawVec_padding(vec_r) &*&
    ref_readonly_end_token(?raw_r, &(*vec_r).inner, h/4) &*& ref_initialized(raw_r) &*&
    [h/4](*(&(*vec_r).inner) |-> before.buf.inner) &*&
    ref_readonly_end_token(?inner_r, raw_r, h/8) &*& ref_initialized(inner_r) &*&
    [h/8](*raw_r |-> before.buf.inner) &*& [h/8](*inner_r |-> before.buf.inner) &*&
    if h == 1 {
        header == x &*& length == before.len &*&
        end_reborrow_token(k, 'a, Vec_full_borrow_content::<T, A>(currentThread, x)) &*&
        close_full_borrow_token_strong_(k, Vec_full_borrow_content::<T, A>(currentThread, x), q) &*&
        if q < 1 { [1 - q]saved(local) } else { q == 1 }
    } else {
        h == 1/2 &*& len > 0 &*&
        ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
        [1/2](*x |-> ?shorter) &*& shorter.len == len - 1 &*& shorter.buf == before.buf &*&
        length == shorter.len &*&
        close_full_borrow_token(Vec_full_borrow_content::<T, A>(currentThread, x), q, 'a)
    };
@*/
/*@
safety_proof {
    let t = _t;
    let receiver = Vec_full_borrow_content::<T, A>(t, x);
    let q = _q_a;
    // Start the reborrow before the push call. The header and storage
    // are explicit in the functional contract, including on unwind.
    let local = begin_lifetime();
    let k = lifetime_intersection('a, local);
    lifetime_token_inv('a);
    close exists(local);
    close exists(q);
    if q < 1 { close [1 - q]saved(local); }
    close_lifetime_intersection_token(q, 'a, local);
    reborrow(k, 'a, receiver);
    open_full_borrow_strong_(k, receiver);
    open Vec_full_borrow_content::<T, A>(t, x)();
    open <vec::Vec<T, A>>.own(t, ?v);
    open_points_to(&(*x).buf);
    close_points_to(x);
    let outcome = call();
    match outcome {
        returning(r) => {
            leak full_borrow('a, Vec_full_borrow_content::<T, A>(_t, x));
            close <returned::Returned<T, std::option::Option<T>>>.own(_t, r);
        }
        unwinding => {
            assert Vec(_t, ?v0, ?id, ?p, ?cap, ?n);
            assert [?h]vec::struct_Vec_padding(?r);
            // Push holds the whole header. Pop split it to read capacity
            // after its decrement. The contracts distinguish these cases.
            if h == 1 {
                vec::restore_header(x, 1, v0);
                close <vec::Vec<T, A>>.own(_t, v0);
                open_points_to(x);
                close_points_to(&(*x).buf);
                close Vec_full_borrow_content::<T, A>(_t, x)();
                vec::finish_receiver(k, _t, x);
                end_child('a, local, receiver, _q_a);
            } else {
                assert [1/2](*x |-> ?shorter);
                vec::restore_header(r, 1/2, shorter);
                end_ref_readonly(r);
                assert *x |-> ?w;
                vec::Vec_inv();
                vec::retire_last(_t, id.lft, p, n, cap);
                open Vec(_t, v0, id, p, cap, n);
                close Vec(_t, w, id, p, cap, n - 1);
                close <vec::Vec<T, A>>.own(_t, w);
                open_points_to(x);
                close_points_to(&(*x).buf);
                close Vec_full_borrow_content::<T, A>(_t, x)();
                close_full_borrow(receiver);
            }
            leak full_borrow('a, receiver);
        }
    }
}
@*/
{
    match x.push_within_capacity(value) {
        Err(item) => {
            //@ close <vec::Vec<T, A>>.own(t, v);
            //@ open_points_to(x);
            //@ close_points_to(&(*x).buf);
            //@ close Vec_full_borrow_content::<T, A>(t, x)();
            //@ vec::finish_receiver(k, t, x);
            //@ end_child('a, local, receiver, q);
            //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
            return Returned { original: item, popped: Some(replacement) };
        }
        Ok(slot) => {
            // Temporarily lend the allocator token for this exact child
            // lifetime. The end token pins the fraction needed for trade back.
            //@ let ka = lft_of_type::<A>();
            //@ let part = lend_allocator(func_lft, k, ka);
            //@ vec::Vec_inv();
            //@ lifetime_inclusion_trans(k, ka, id.lft);
            // Use the public method's conversion and its inverse. Neither
            // the header nor the prefix is accessible while using the slot.
            //@ vec::lend_slot(k, t, x, id, p, n);
            //@ open_full_borrow(q, k, <T>.full_borrow_content(t, slot));
            //@ open_full_borrow_content(t, slot);
            let original = core::mem::replace(slot, replacement);
            //@ close_full_borrow_content(t, slot);
            //@ close_full_borrow(<T>.full_borrow_content(t, slot));
            //@ leak full_borrow(k, <T>.full_borrow_content(t, slot));
            //@ end_child('a, local, receiver, q);
            //@ recover_allocator(func_lft, k, ka, part);
            // Pop uses the recovered parent. The full borrow has hidden
            // the values. The separate round_trip client proves identity.
            //@ open_full_borrow(q, 'a, receiver);
            //@ open Vec_full_borrow_content::<T, A>(t, x)();
            //@ open <vec::Vec<T, A>>.own(t, ?v1);
            //@ open_points_to(&(*x).buf);
            //@ close_points_to(x);
            let popped = x.pop();
            //@ assert *x |-> ?v2;
            //@ close <vec::Vec<T, A>>.own(t, v2);
            //@ open_points_to(x);
            //@ close_points_to(&(*x).buf);
            //@ close Vec_full_borrow_content::<T, A>(t, x)();
            //@ close_full_borrow(receiver);
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original, popped }
        }
    }
}
