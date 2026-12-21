// Safe client for the exact contents before and after a slot loan.
use crate::alloc::Allocator;
use crate::returned::Returned;
use crate::vec::Vec;
//@ use std::option::Option;
//@ use vec::{Vec, Vec_full_borrow_content};

/*@
// One half records the value visible to the lender. The other half stays
// with the unique typed slot and ownership of its current contents.
pred_ctor tracked_slot<T>(t: thread_id_t, k: lifetime_t, p: *T, key: i32)() =
    points_to_at_lft(k, p, ?item) &*& <T>.own(t, item) &*& [1/2]ghost_cell::<T>(key, item);

pred_ctor saved_vec<T, A>(t: thread_id_t, x: *Vec<T, A>, v: Vec<T, A>, id: std::alloc::alloc_id_t,
                         p: *T, cap: usize, n: usize, xs: list<T>, tail_: list<option<T>>)() =
    *x |-> v &*& Vec(t, v, id, p, cap, n + 1) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), tail_);

lem take_prefix<T>(xs: list<T>, ys: list<T>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(x, rest) => { take_prefix(rest, ys); }
    }
}
@*/

pub(crate) fn round_trip<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& *x |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*& v.len == n &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.len == v.len &*& w.buf == v.buf &*& Vec(currentThread, w, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, if n == cap { spare } else { cons(some(replacement), tail(spare)) }) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    Vec(currentThread, ?before, id, p, cap, ?len) &*&
    array_at_lft(id.lft, p, len, ?prefix) &*& foreach(prefix, own(currentThread)) &*&
    array_at_lft_(id.lft, p + len, cap - len, ?rest) &*&
    [?h]vec::struct_Vec_padding(?header) &*& [h](*header).len |-> ?length &*&
    ref_readonly_end_token(?vec_r, &(*header).buf, h/2) &*& ref_initialized(vec_r) &*&
    [h/2](*(&(*header).buf) |-> before.buf) &*&
    [h/2]raw_vec::struct_RawVec_padding(vec_r) &*&
    ref_readonly_end_token(?raw_r, &(*vec_r).inner, h/4) &*& ref_initialized(raw_r) &*&
    [h/4](*(&(*vec_r).inner) |-> before.buf.inner) &*&
    ref_readonly_end_token(?inner_r, raw_r, h/8) &*& ref_initialized(inner_r) &*&
    [h/8](*raw_r |-> before.buf.inner) &*& [h/8](*inner_r |-> before.buf.inner) &*&
    if h == 1 {
        header == x &*& length == v.len &*& before == v &*& len == n &*& prefix == xs &*& rest == spare
    } else {
        h == 1/2 &*& n < cap &*& len == n + 1 &*& prefix == append(xs, [replacement]) &*& rest == tail(spare) &*&
        ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
        [1/2](*x |-> ?shorter) &*& shorter.len == n &*& shorter.buf == v.buf &*&
        length == n &*& before.buf == v.buf
    };
@*/
/*@
safety_proof {
    let t = _t;
    let receiver = Vec_full_borrow_content::<T, A>(t, x);
    open_full_borrow(_q_a, 'a, receiver);
    open Vec_full_borrow_content::<T, A>(t, x)();
    open <vec::Vec<T, A>>.own(t, ?init);
    // Expose the length equality stored in Vec to the functional proof.
    open Vec(t, init, ?aid0, ?p0, ?cap0, ?n0);
    close Vec(t, init, aid0, p0, cap0, n0);
    open_points_to(&(*x).buf);
    close_points_to(x);
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <std::option::Option<T>>.own(t, pair.popped);
            close <returned::Returned<T, std::option::Option<T>>>.own(t, pair);
        }
        unwinding => {
            assert Vec(t, ?v0, ?aid, ?base, ?capacity, ?size);
            assert [?h]vec::struct_Vec_padding(?r);
            if h == 1 {
                vec::restore_header(x, 1, v0);
            } else {
                assert [1/2](*x |-> ?shorter);
                vec::restore_header(r, 1/2, shorter);
                end_ref_readonly(r);
                assert *x |-> ?w;
                vec::Vec_inv();
                vec::retire_last(t, aid.lft, base, size, capacity);
                open Vec(t, v0, aid, base, capacity, size);
                close Vec(t, w, aid, base, capacity, size - 1);
            }
        }
    }
    assert *x |-> ?last;
    close <vec::Vec<T, A>>.own(t, last);
    open_points_to(x);
    close_points_to(&(*x).buf);
    close Vec_full_borrow_content::<T, A>(t, x)();
    close_full_borrow(receiver);
    leak full_borrow('a, receiver);
}
@*/
{
    match x.push_within_capacity(value) {
        Err(original) => {
            //@ assert n == cap;
            Returned { original, popped: Some(replacement) }
        }
        Ok(slot) => {
            //@ let t = currentThread;
            //@ vec::Vec_inv();
            //@ assert n < cap;
            //@ assert slot == p + n;
            //@ assert *x |-> ?inserted;
            // The slot loan ends locally and is bounded by the allocation.
            //@ let local = begin_lifetime();
            //@ let k = lifetime_intersection(func_lft, local);
            //@ close_lifetime_intersection_token(1, func_lft, local);
            //@ lifetime_inclusion_trans(k, func_lft, 'a);
            //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<A>());
            //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);

            // Lend the complete state, retaining only the slot handle.
            //@ let key = create_ghost_cell(value);
            //@ let frame = saved_vec(t, x, inserted, id, p, cap, n, xs, tail(spare));
            //@ let cell = tracked_slot(t, id.lft, slot, key);
            //@ close saved_vec::<T, A>(t, x, inserted, id, p, cap, n, xs, tail(spare))();
            //@ close tracked_slot::<T>(t, id.lft, slot, key)();
            //@ close sep(frame, cell)();
            //@ borrow(k, sep(frame, cell));
            //@ full_borrow_split(k, frame, cell);
            //@ leak full_borrow(k, frame);

            // Both halves agree on the displaced value. Updating the record
            // requires both halves and closing the slot checks the new value.
            //@ open_full_borrow(1/2, k, cell);
            //@ open tracked_slot::<T>(t, id.lft, slot, key)();
            //@ let q = lifetime_token_trade(k, 1/2, id.lft);
            //@ open_points_to_at_lft(slot, q);
            //@ assert *slot |-> value;
            //@ let next = replacement;
            let original = core::mem::replace(slot, replacement);
            //@ close_points_to_at_lft(slot);
            //@ lifetime_token_trade_back(q, id.lft);
            //@ ghost_cell_mutate(key, next);
            //@ close tracked_slot::<T>(t, id.lft, slot, key)();
            //@ close_full_borrow(cell);
            //@ leak full_borrow(k, cell);

            // End the loan before reclaiming the prefix and rebuilding Vec.
            //@ open_lifetime_intersection_token(1, func_lft, local);
            //@ end_lifetime(local);
            //@ lifetime_intersection_symm(func_lft, local);
            //@ close_lifetime_intersection_dead_token(local, func_lft);
            //@ borrow_end(k, sep(frame, cell));
            //@ open sep(frame, cell)();
            //@ open saved_vec::<T, A>(t, x, inserted, id, p, cap, n, xs, tail(spare))();
            //@ open tracked_slot::<T>(t, id.lft, slot, key)();
            //@ assert points_to_at_lft(id.lft, slot, next);
            //@ ghost_cell_leak::<T>(key);
            //@ close array_at_lft(id.lft, p + (n + 1), 0, nil);
            //@ close array_at_lft(id.lft, p + n, 1, [next]);
            //@ array_at_lft_join(p);
            //@ close own::<T>(t)(next);
            //@ close foreach::<T>(nil, own(t));
            //@ close foreach([next], own(t));
            //@ foreach_append(xs, [next]);
            let popped = x.pop();
            //@ assert *x |-> ?final_vec;
            //@ open Vec(t, final_vec, id, p, cap, n);
            //@ close Vec(t, final_vec, id, p, cap, n);
            //@ nth_append_r(xs, [next], 0);
            //@ take_prefix(xs, [next]);
            Returned { original, popped }
        }
    }
}
