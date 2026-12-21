// A closed slot loan. The lender trades once and holds the receipt
// until it gets the same fraction back. See LICENSE-VeriFast for the
// underlying borrow rules and the typed points-to specifications.
/*@
pred_ctor support<T>(storage: lifetime_t, cap: usize, f: real)() =
    if cap == 0 || std::mem::size_of::<T>() == 0 { true } else { [f]lifetime_token(storage) };

pred_ctor backing<T>(storage: lifetime_t, cap: usize)() =
    exists::<real>(?f) &*& support::<T>(storage, cap, f)();

// A lender supplies any covered duration r. No duration or token is
// required for an empty allocation, empty byte representation or
// storage covering 'static. Only the lender retains the trading right.
fix needs_token<T>(storage: lifetime_t, cap: usize) -> bool {
    cap != 0 && std::mem::size_of::<T>() != 0 && !lifetime_inclusion('static, storage)
}

pred trade<T>(storage: lifetime_t, cap: usize, r: lifetime_t, q: real, f: real) =
    if cap == 0 || std::mem::size_of::<T>() == 0 {
        true
    } else {
        if lifetime_inclusion('static, storage) {
            close_lifetime_trade_token(f, storage, _, 'static)
        } else {
            close_lifetime_trade_token(f, storage, q, r)
        }
    };

lem fund<T>(storage: lifetime_t, cap: usize, r: lifetime_t, q: real)
    nonghost_callers_only
    req if needs_token::<T>(storage, cap) { lifetime_inclusion(r, storage) == true &*& [q]lifetime_token(r) } else { true };
    ens trade::<T>(storage, cap, r, q, ?f) &*& support::<T>(storage, cap, f)();
{
    if cap == 0 || std::mem::size_of::<T>() == 0 {
        close support::<T>(storage, cap, 1/2)();
        close trade::<T>(storage, cap, r, q, 1/2);
    } else {
        if lifetime_inclusion('static, storage) {
            produce_lifetime_token_static();
            assert [?z]lifetime_token('static);
            let f = lifetime_token_trade('static, z, storage);
            close support::<T>(storage, cap, f)();
            close trade::<T>(storage, cap, r, q, f);
        } else {
            let f = lifetime_token_trade(r, q, storage);
            close support::<T>(storage, cap, f)();
            close trade::<T>(storage, cap, r, q, f);
        }
    }
}

lem repay<T>(storage: lifetime_t, cap: usize, r: lifetime_t, q: real)
    nonghost_callers_only
    req trade::<T>(storage, cap, r, q, ?f) &*& support::<T>(storage, cap, f)();
    ens if needs_token::<T>(storage, cap) { [q]lifetime_token(r) } else { true };
{
    open trade::<T>(storage, cap, r, q, f);
    open support::<T>(storage, cap, f)();
    if cap != 0 && std::mem::size_of::<T>() != 0 {
        lifetime_token_trade_back(f, storage);
        if lifetime_inclusion('static, storage) {
            leak [_]lifetime_token('static);
        }
    }
}

// Empty byte representations can use a static token without
// changing the logical value or giving up its separate owner.
lem lend_zst<T>(storage: lifetime_t, p: *T)
    req std::mem::size_of::<T>() == 0 &*& points_to_at_lft(storage, p, ?v);
    ens *p |-> v &*& close_points_to_at_lft_token(1, 'static, p, _);
{
    move_zst_cell(storage, 'static, p);
    produce_lifetime_token_static();
    assert [?z]lifetime_token('static);
    open_points_to_at_lft(p, z);
}

pred_ctor receipt<T>(storage: lifetime_t, p: *T, f: real)() =
    if std::mem::size_of::<T>() == 0 {
        close_points_to_at_lft_token(1, 'static, p, _)
    } else {
        close_points_to_at_lft_token(1, storage, p, f)
    };

// The exact client keeps half the record outside. For a public
// reference there is no record and the predicates reduce to the
// standard reference contents.
pred_ctor marked<T>(storage: lifetime_t, t: thread_id_t, p: *T, key: i32)() =
    points_to_at_lft(storage, p, ?v) &*& <T>.own(t, v) &*& [1/2]ghost_cell(key, v);

pred_ctor current<T>(t: thread_id_t, p: *T, key: i32)() =
    *p |-> ?v &*& <T>.own(t, v) &*& [1/2]ghost_cell(key, v);

fix input_cell<T>(storage: lifetime_t, t: thread_id_t, p: *T, track: bool, key: i32) -> pred() {
    if track { marked(storage, t, p, key) } else { full_borrow_content_at_lft(storage, t, p) }
}

fix output_cell<T>(t: thread_id_t, p: *T, track: bool, key: i32) -> pred() {
    if track { current(t, p, key) } else { <T>.full_borrow_content(t, p) }
}

// Convert a closed joint loan to the reference and an inaccessible
// receipt. Neither implication opens the borrow at k. Only the returned
// reference allows its holder to access the value.
lem activate_slot<T>(k: lifetime_t, storage: lifetime_t, cap: usize, f: real, t: thread_id_t, p: *T, track: bool, key: i32)
    nonghost_callers_only
    req cap > 0 &*& full_borrow(k, sep(input_cell(storage, t, p, track, key), support::<T>(storage, cap, f)));
    ens full_borrow(k, output_cell(t, p, track, key));
{
    let held = receipt(storage, p, f);
    let b = support::<T>(storage, cap, f);
    let cell = input_cell(storage, t, p, track, key);
    let owned = output_cell(t, p, track, key);
    let src = sep(cell, b);
    let dst = sep(owned, held);
    produce_lem_ptr_chunk implies(src, dst)() {
        open sep(cell, b)();
        if track {
            open marked::<T>(storage, t, p, key)();
        } else {
            open full_borrow_content_at_lft::<T>(storage, t, p)();
        }
        open support::<T>(storage, cap, f)();
        if std::mem::size_of::<T>() == 0 {
            lend_zst(storage, p);
        } else {
            open_points_to_at_lft(p, f);
        }
        if track {
            close current::<T>(t, p, key)();
        } else {
            close_full_borrow_content(t, p);
        }
        close receipt::<T>(storage, p, f)();
        close sep(owned, held)();
    } {
        produce_lem_ptr_chunk implies(dst, src)() {
            open sep(owned, held)();
            open receipt::<T>(storage, p, f)();
            if track {
                open current::<T>(t, p, key)();
            } else {
                open_full_borrow_content(t, p);
            }
            assert *p |-> ?later;
            close_points_to_at_lft(p);
            if std::mem::size_of::<T>() == 0 {
                leak [_]lifetime_token('static);
                move_zst_cell('static, storage, p);
            }
            assert points_to_at_lft(storage, p, later);
            close support::<T>(storage, cap, f)();
            if track {
                close marked::<T>(storage, t, p, key)();
            } else {
                close full_borrow_content_at_lft::<T>(storage, t, p)();
            }
            close sep(cell, b)();
        } {
            full_borrow_implies(k, src, dst);
            full_borrow_split(k, owned, held);
            leak full_borrow(k, held);
        }
    }
}
@*/

/*@
// The lender can prepare the new owner with just the ordinary array
// resources whenever there are no bytes or the storage covers 'static.
lem plain_owner<T, A>(t: thread_id_t, v: Vec<T, A>)
    nonghost_callers_only
    req Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*&
        (cap == 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft)) == true;
    ens <Vec<T, A>>.own(t, v);
{
    fund::<T>(id.lft, cap, 'static, 1/2);
    assert trade::<T>(id.lft, cap, 'static, 1/2, ?f);
    // There is no debt to this caller. The static token is persistent.
    leak trade::<T>(id.lft, cap, 'static, 1/2, f);
    close exists(f);
    close backing::<T>(id.lft, cap)();
    close <Vec<T, A>>.own(t, v);
}

// For a nonempty allocation that can expire, the allocator's lifetime
// suffices to fund the owner. Repayment needs the same backing fraction.
// The exact client keeps it indexed across its child loan.
lem supported_owner<T, A>(t: thread_id_t, v: Vec<T, A>)
    nonghost_callers_only
    req Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*&
        needs_token::<T>(id.lft, cap) == true &*& [?q]lifetime_token(lft_of_type::<A>());
    ens <Vec<T, A>>.own(t, v) &*& trade::<T>(id.lft, cap, lft_of_type::<A>(), q, _);
{
    Vec_inv();
    let r = lft_of_type::<A>();
    fund::<T>(id.lft, cap, r, q);
    assert trade::<T>(id.lft, cap, r, q, ?f);
    close exists(f);
    close backing::<T>(id.lft, cap)();
    close <Vec<T, A>>.own(t, v);
}
@*/
