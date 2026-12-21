// The driver supplies the ordinary view, frame and cleanup clauses from
// loans.rs and round_trip.rs (LICENSE-VeriFast). No allocator token or
// storage witness is part of the view.
fn use_ordinary<'a, T, A: Allocator>(view: Loan<'a, T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& 0 < q &*& q < 1 &*&
    *view.ptr |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    *view.ptr |-> ?w &*& w.buf == v.buf &*& Vec(currentThread, w, id, p, cap, n) &*&
    array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
    array_at_lft_(id.lft, p + n, cap - n, ?unused) &*&
    <T>.own(currentThread, result.original) &*& <std::option::Option<T>>.own(currentThread, result.popped) &*&
    if n == cap {
        w == v &*& unused == spare &*& result.original == value &*& result.popped == Option::Some(replacement)
    } else {
        result.popped != Option::None &*& tail(unused) == tail(spare)
    };
@*/
/*@
FAILURE
@*/
/*@
safety_proof {
    let t = _t;
    let x = view.ptr;
    open <Loan<'a, T, A>>.own(t, view);
    let receiver = contents::<T, A>(t, x);
    lifetime_token_inv('a);
    open_full_borrow(_q_a/2, 'a, receiver);
    open contents::<T, A>(t, x)();
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <returned::Returned<T, std::option::Option<T>>>.own(t, pair);
        }
        unwinding => {
            CLEANUP
        }
    }
    close contents::<T, A>(t, x)();
    close_full_borrow(receiver);
    leak full_borrow('a, receiver);
}
@*/
{
    let x = view.ptr;
    match x.push_within_capacity(value) {
        Err(original) => {
            //@ close <std::option::Option<T>>.own(currentThread, Option::Some(replacement));
            Returned { original, popped: Some(replacement) }
        }
        Ok(slot) => {
            //@ let t = currentThread;
            //@ vec::Vec_inv();
            //@ assert n < cap;
            //@ assert slot == p + n;
            //@ assert *x |-> ?inserted;
            // Keep the receiver lifetime distinct from the supporting
            // call lifetime. End the child before pop can unwind.
            //@ let local = begin_lifetime();
            //@ let k = lifetime_intersection('a, local);
            //@ close_lifetime_intersection_token(q, 'a, local);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ close vec::support::<T>(id.lft, cap, func_lft, 1/2)();
            //@ let b = vec::support::<T>(id.lft, cap, func_lft, 1/2);
            //@ let frame = saved_vec(t, x, inserted, id, p, cap, n, xs, tail(spare));
            //@ let cell = full_borrow_content_at_lft(id.lft, t, slot);
            //@ close saved_vec::<T, A>(t, x, inserted, id, p, cap, n, xs, tail(spare))();
            //@ close full_borrow_content_at_lft::<T>(id.lft, t, slot)();
            //@ close sep(cell, b)();
            //@ close sep(frame, sep(cell, b))();
            //@ borrow(k, sep(frame, sep(cell, b)));
            //@ full_borrow_split(k, frame, sep(cell, b));
            //@ leak full_borrow(k, frame);
            // Use the same conversion as the public push prototype.
            //@ vec::activate_slot(k, id.lft, cap, func_lft, 1/2, t, slot);
            //@ open_full_borrow(q, k, <T>.full_borrow_content(t, slot));
            //@ open_full_borrow_content(t, slot);
            let original = core::mem::replace(slot, replacement);
            //@ close_full_borrow_content(t, slot);
            //@ close_full_borrow(<T>.full_borrow_content(t, slot));
            //@ leak full_borrow(k, <T>.full_borrow_content(t, slot));

            //@ open_lifetime_intersection_token(q, 'a, local);
            //@ end_lifetime(local);
            //@ lifetime_intersection_symm('a, local);
            //@ close_lifetime_intersection_dead_token(local, 'a);
            //@ borrow_end(k, sep(frame, sep(cell, b)));
            //@ open sep(frame, sep(cell, b))();
            //@ open sep(cell, b)();
            //@ open vec::support::<T>(id.lft, cap, func_lft, 1/2)();
            //@ assert lifetime_token(func_lft);
            //@ open saved_vec::<T, A>(t, x, inserted, id, p, cap, n, xs, tail(spare))();
            //@ open full_borrow_content_at_lft::<T>(id.lft, t, slot)();
            //@ assert points_to_at_lft(id.lft, slot, ?next);
            RESTORE
            //@ take_prefix(xs, [next]);
            let popped = x.pop();
            //@ close <std::option::Option<T>>.own(t, popped);
            Returned { original, popped }
        }
    }
}
