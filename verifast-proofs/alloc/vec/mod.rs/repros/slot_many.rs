// Test client for the loan in tracked.rs. Header recovery follows slot_drop.rs
// and round_trip.rs (LICENSE-VeriFast).
// Directly reuse the reference returned by push for any number of exchanges.
// The two fields hold the outside and popped owners. Rejection returns both inputs.
fn round_trip_many<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T, count: usize, discard: bool)
    -> Returned<Option<T>, Option<T>>
/*@
req exists(false) &*& thread_token(currentThread) &*& *x |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*& v.len == n &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
    vec::active(currentThread, x, v, id, p, cap, n, xs, spare, ?loan, 1, ?key) &*&
    borrow_end_token(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key)) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.len == v.len &*& w.buf == v.buf &*& Vec(currentThread, w, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, if n == cap { spare } else { cons(some(if count % 2 == 0 { value } else { replacement }), tail(spare)) }) &*&
    <std::option::Option<T>>.own(currentThread, result.original) &*&
    <std::option::Option<T>>.own(currentThread, result.popped) &*&
    if n == cap {
        w == v &*& result.original == Option::Some(value) &*& result.popped == Option::Some(replacement)
    } else {
        n < cap &*& result.popped == Option::Some(if count % 2 == 0 { value } else { replacement }) &*&
        result.original == (if discard { Option::None } else { Option::Some(if count % 2 == 0 { replacement } else { value }) })
    };
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    // Only an unwind from the explicit drop leaves the slot loan live.
    exists::<bool>(?dropping) &*& if dropping {
        discard == true &*& n < cap &*& lifetime_token(loan) &*&
        full_borrow(loan, vec::tracked(currentThread, id.lft, p + n, key)) &*&
        [1/2]ghost_cell::<option<T>>(key, some(if count % 2 == 0 { value } else { replacement })) &*&
        borrow_end_token(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key))
    } else {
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
            vec::active(currentThread, x, v, id, p, cap, n, xs, spare, loan, 1, key) &*&
            borrow_end_token(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key)) &*&
            header == x &*& length == v.len &*& before == v &*& len == n &*& prefix == xs &*& rest == spare
        } else {
            h == 1/2 &*& n < cap &*& len == n + 1 &*& prefix == append(xs, [if count % 2 == 0 { value } else { replacement }]) &*& rest == tail(spare) &*&
            ref_readonly_end_token(header, x, 1/2) &*& ref_initialized(header) &*&
            [1/2](*x |-> ?shorter) &*& shorter.len == n &*& shorter.buf == v.buf &*&
            length == n &*& before.buf == v.buf
        }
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
    assert array_at_lft(aid0.lft, p0, n0, ?orig);
    assert array_at_lft_(aid0.lft, p0 + n0, cap0 - n0, ?free);
    let local = begin_lifetime();
    let tag = create_ghost_cell::<option<T>>(none);
    let state = vec::snapshot(t, x, init, aid0, p0, cap0, n0, orig, free, tag);
    close vec::snapshot::<T, A>(t, x, init, aid0, p0, cap0, n0, orig, free, tag)();
    borrow(local, state);
    close exists(false);
    vec::start(local, t, x, init, aid0, p0, cap0, n0, orig, free, tag);
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <returned::Returned<std::option::Option<T>, std::option::Option<T>>>.own(t, pair);
        }
        unwinding => {
            open exists::<bool>(?dropping);
            if dropping {
                // Recover the value after exactly count exchanges even on a destructor panic.
                leak full_borrow(local, vec::tracked(t, aid0.lft, p0 + n0, tag));
                end_lifetime(local);
                borrow_end(local, state);
                open vec::snapshot::<T, A>(t, x, init, aid0, p0, cap0, n0, orig, free, tag)();
                assert array_at_lft(aid0.lft, p0, n0 + 1, append(orig, [if count % 2 == 0 { value } else { replacement }]));
                assert foreach(append(orig, [if count % 2 == 0 { value } else { replacement }]), own(t));
                assert array_at_lft_(aid0.lft, p0 + (n0 + 1), cap0 - (n0 + 1), tail(free));
                ghost_cell_leak::<option<T>>(tag);
            } else {
                assert Vec(t, ?v0, ?aid, ?base, ?capacity, ?size);
                assert [?h]vec::struct_Vec_padding(?r);
                if h == 1 {
                    vec::restore_header(x, 1, v0);
                    vec::cancel(t, x);
                    end_lifetime(local);
                    borrow_end(local, state);
                    open vec::snapshot::<T, A>(t, x, init, aid0, p0, cap0, n0, orig, free, tag)();
                    ghost_cell_leak::<option<T>>(tag);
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
            //@ end_lifetime(loan);
            //@ borrow_end(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key));
            //@ open vec::snapshot::<T, A>(currentThread, x, v, id, p, cap, n, xs, spare, key)();
            //@ ghost_cell_leak::<option<T>>(key);
            //@ open exists(false);
            //@ close <std::option::Option<T>>.own(currentThread, Option::Some(original));
            //@ close <std::option::Option<T>>.own(currentThread, Option::Some(replacement));
            Returned { original: Some(original), popped: Some(replacement) }
        }
        Ok(slot) => {
            //@ let t = currentThread;
            //@ assert n < cap;
            //@ assert slot == p + n;
            //@ let cell = vec::tracked(t, id.lft, slot, key);
            //@ let input = replacement;
            //@ let initial = value;
            // Counting down covers usize::MAX without incrementing a Rust counter.
            let mut pending = Some(replacement);
            let mut left = count;
            //@ div_rem_nonneg_unique(count - left, 2, 0, 0);
            //@ assert (count - left) % 2 == 0;
            loop {
                /*@
                inv thread_token(t) &*& lifetime_token(func_lft) &*& lifetime_token(loan) &*&
                    full_borrow(loan, cell) &*& [1/2]ghost_cell::<option<T>>(key, some(?inside)) &*&
                    left <= count &*& pending |-> Option::Some(?outside) &*& <T>.own(t, outside) &*&
                    if (count - left) % 2 == 0 { inside == initial &*& outside == input }
                    else { inside == input &*& outside == initial };
                @*/
                if left == 0 {
                    break;
                }
                //@ let steps = count - left;
                //@ div_rem_nonneg(steps, 2);
                /*@
                if steps % 2 < 1 {
                    assert steps % 2 == 0;
                    div_rem_nonneg_unique(steps + 1, 2, steps / 2, 1);
                } else {
                    assert steps % 2 == 1;
                    div_rem_nonneg_unique(steps + 1, 2, steps / 2 + 1, 0);
                }
                @*/
                //@ open_full_borrow(1/2, loan, cell);
                //@ open vec::tracked::<T>(t, id.lft, slot, key)();
                //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
                //@ open_points_to_at_lft(slot, q);
                //@ assert *slot |-> inside;
                //@ close <std::option::Option<T>>.own(t, Option::None);
                // take leaves None in pending for the implicit drop at assignment.
                pending = Some(core::mem::replace(slot, pending.take().unwrap()));
                //@ close_points_to_at_lft(slot);
                //@ lifetime_token_trade_back(q, id.lft);
                //@ ghost_cell_mutate(key, some(outside));
                //@ close vec::tracked::<T>(t, id.lft, slot, key)();
                //@ close_full_borrow(cell);
                left -= 1;
                //@ assert (count - left) % 2 == (if steps % 2 == 0 { 1 } else { 0 });
            }
            //@ let next = if count % 2 == 0 { initial } else { input };
            // Keep the loan live across the explicit drop. Its unwind branch
            // must recover the same prefix and final element as the normal exit.
            if discard {
                //@ open exists(false);
                //@ close exists(true);
                //@ close <std::option::Option<T>>.own(t, Option::None);
                core::mem::drop(pending.take().unwrap());
                //@ open exists(true);
                //@ close exists(false);
            } else {
                //@ close <std::option::Option<T>>.own(t, Option::Some(outside));
            }
            //@ leak full_borrow(loan, cell);
            //@ end_lifetime(loan);
            //@ borrow_end(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key));
            //@ open vec::snapshot::<T, A>(currentThread, x, v, id, p, cap, n, xs, spare, key)();
            //@ ghost_cell_leak::<option<T>>(key);
            //@ assert array_at_lft(id.lft, p, n + 1, append(xs, [next]));
            //@ assert foreach(append(xs, [next]), own(t));
            let popped = x.pop();
            //@ assert *x |-> ?final_vec;
            //@ open Vec(t, final_vec, id, p, cap, n);
            //@ close Vec(t, final_vec, id, p, cap, n);
            //@ nth_append_r(xs, [next], 0);
            //@ take_prefix(xs, [next]);
            //@ open exists(false);
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original: pending, popped }
        }
    }
}
