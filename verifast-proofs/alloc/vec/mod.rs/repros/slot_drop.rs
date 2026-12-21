// Test client inserted into the tracked loan module. The common claims
// and header recovery follow round_trip.rs and tracked.rs (LICENSE-VeriFast).
// On success the option in the first field is empty because the original
// element has been handed to drop. On rejection it still owns the input.
fn round_trip_drop<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T, final_value: T)
    -> Returned<Returned<Option<T>, T>, Option<T>>
/*@
req exists(false) &*& thread_token(currentThread) &*& *x |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*& v.len == n &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
    vec::active(currentThread, x, v, id, p, cap, n, xs, spare, ?loan, 1, ?key) &*&
    borrow_end_token(loan, vec::snapshot(currentThread, x, v, id, p, cap, n, xs, spare, key)) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*& <T>.own(currentThread, final_value);
@*/
/*@
ens thread_token(currentThread) &*& *x |-> ?w &*& w.len == v.len &*& w.buf == v.buf &*& Vec(currentThread, w, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, if n == cap { spare } else { cons(some(final_value), tail(spare)) }) &*&
    <T>.own(currentThread, replacement) &*& <T>.own(currentThread, final_value) &*&
    result.original.popped == replacement &*& result.popped == Option::Some(final_value) &*&
    if n == cap {
        <T>.own(currentThread, value) &*& result.original.original == Option::Some(value)
    } else {
        n < cap &*& result.original.original == Option::None
    };
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    // Only an unwind from the explicit drop leaves the slot loan live.
    exists::<bool>(?dropping) &*& if dropping {
        n < cap &*& lifetime_token(loan) &*&
        full_borrow(loan, vec::tracked(currentThread, id.lft, p + n, key)) &*&
        [1/2]ghost_cell::<option<T>>(key, some(replacement)) &*&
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
            h == 1/2 &*& n < cap &*& len == n + 1 &*& prefix == append(xs, [final_value]) &*& rest == tail(spare) &*&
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
            close <std::option::Option<T>>.own(t, pair.popped);
            close <std::option::Option<T>>.own(t, pair.original.original);
            close <returned::Returned<std::option::Option<T>, T>>.own(t, pair.original);
            close <returned::Returned<returned::Returned<std::option::Option<T>, T>, std::option::Option<T>>>.own(t, pair);
        }
        unwinding => {
            open exists::<bool>(?dropping);
            if dropping {
                // The slot still holds the first replacement. Check the
                // exact prefix, suffix and new length before closing Vec.
                leak full_borrow(local, vec::tracked(t, aid0.lft, p0 + n0, tag));
                end_lifetime(local);
                borrow_end(local, state);
                open vec::snapshot::<T, A>(t, x, init, aid0, p0, cap0, n0, orig, free, tag)();
                assert array_at_lft(aid0.lft, p0, n0 + 1, append(orig, [replacement]));
                assert foreach(append(orig, [replacement]), own(t));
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
            Returned {
                original: Returned { original: Some(original), popped: replacement },
                popped: Some(final_value),
            }
        }
        Ok(slot) => {
            //@ let t = currentThread;
            //@ assert n < cap;
            //@ assert slot == p + n;
            //@ let cell = vec::tracked(t, id.lft, slot, key);
            //@ open_full_borrow(1/2, loan, cell);
            //@ open vec::tracked::<T>(t, id.lft, slot, key)();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(slot, q);
            //@ assert *slot |-> value;
            //@ let first = replacement;
            // Keep the displaced owner in a local while closing the slot.
            let mut displaced = Some(core::mem::replace(slot, replacement));
            //@ close_points_to_at_lft(slot);
            //@ lifetime_token_trade_back(q, id.lft);
            //@ ghost_cell_mutate(key, some(first));
            //@ close vec::tracked::<T>(t, id.lft, slot, key)();
            //@ close_full_borrow(cell);
            //@ open exists(false);
            //@ close exists(true);
            //@ close <std::option::Option<T>>.own(t, Option::None);
            // The pinned contract for this explicit call exposes unwind.
            core::mem::drop(displaced.take().unwrap());
            // Only a normal return permits the second exchange.
            //@ open exists(true);
            //@ close exists(false);
            //@ open_full_borrow(1/2, loan, cell);
            //@ open vec::tracked::<T>(t, id.lft, slot, key)();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let q2 = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(slot, q2);
            //@ assert *slot |-> first;
            //@ let next = final_value;
            let saved = core::mem::replace(slot, final_value);
            //@ close_points_to_at_lft(slot);
            //@ lifetime_token_trade_back(q2, id.lft);
            //@ ghost_cell_mutate(key, some(next));
            //@ close vec::tracked::<T>(t, id.lft, slot, key)();
            //@ close_full_borrow(cell);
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
            Returned { original: Returned { original: None, popped: saved }, popped }
        }
    }
}
