// Ghost declarations for the supplemental public proof. These use the
// same storage and borrow rules as verified/vec/mod.rs (LICENSE-VeriFast).
// Zero bytes or static storage need no token. For other storage the
// lender can choose any duration r covered by the allocation. Remember
// the exact fraction so that a temporary lender can recover it.
pred_ctor support<T>(storage: lifetime_t, cap: usize, r: lifetime_t, f: real)() =
    if cap == 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, storage) {
        true
    } else {
        0 < f &*& f <= 1 &*& lifetime_inclusion(r, storage) == true &*& [f]lifetime_token(r)
    };

pred_ctor backing<T>(storage: lifetime_t, cap: usize)() =
    exists::<lifetime_t>(?r) &*& exists::<real>(?f) &*& support::<T>(storage, cap, r, f)();

// Activate the reference for the entire requested lifetime. The inverse
// for the joint loan preserves both the slot and the support fraction.
lem activate_slot<T>(k: lifetime_t, storage: lifetime_t, cap: usize, r: lifetime_t, f: real, t: thread_id_t, p: *T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& cap > 0 &*&
        full_borrow(k, sep(full_borrow_content_at_lft(storage, t, p), support::<T>(storage, cap, r, f)));
    ens [q]lifetime_token(k) &*& full_borrow(k, <T>.full_borrow_content(t, p));
{
    let b = support::<T>(storage, cap, r, f);
    full_borrow_split(k, full_borrow_content_at_lft(storage, t, p), b);
    if std::mem::size_of::<T>() == 0 {
        leak full_borrow(k, b);
        lend_zst(k, storage, t, p);
    } else {
        if lifetime_inclusion('static, storage) {
            static_outlives(k);
            lifetime_inclusion_trans(k, 'static, storage);
            leak full_borrow(k, b);
        } else {
            open_full_borrow_strong_(k, b);
            open support::<T>(storage, cap, r, f)();
            close lifetime_token_(f, r)();
            let token = lifetime_token_(f, r);
            produce_lem_ptr_chunk restore_full_borrow_(True, token, b)() {
                open True();
                open lifetime_token_(f, r)();
                close support::<T>(storage, cap, r, f)();
            } {
                close True();
                close_full_borrow_strong_();
            }
            full_borrow_into_frac(k, token);
            frac_borrow_lft_incl(k, f, r);
            lifetime_inclusion_trans(k, r, storage);
        }
        full_borrow_at_lft_to_full_borrow(k, storage, t, p);
    }
}

// Keep the prefix separate while building the singleton. For ZSTs both
// arrays start at p. The join must still append the slot on the right.
lem append_slot<T>(storage: lifetime_t, p: *T, n: usize)
    req array_at_lft(storage, p, n, ?xs) &*& points_to_at_lft(storage, p + n, ?item) &*&
        n < usize::MAX &*& pointer_within_limits(p + (n + 1)) == true;
    ens array_at_lft(storage, p, n + 1, append(xs, [item]));
{
    {
        pred Prefix() = array_at_lft(storage, p, n, xs);
        if std::mem::size_of::<T>() == 0 { assert p + n == p; }
        close Prefix();
        close array_at_lft(storage, p + (n + 1), 0, nil);
        close array_at_lft(storage, p + n, 1, [item]);
        open Prefix();
        array_at_lft_join(p);
    }
}

// Embed ordinary storage directly in the three cases requiring no
// lifetime token. These are resources from the ordinary Vec predicate.
lem plain_owner<T, A>(t: thread_id_t, v: Vec<T, A>)
    req Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*&
        (cap == 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft)) == true;
    ens <Vec<T, A>>.own(t, v);
{
    close support::<T>(id.lft, cap, 'static, 1/2)();
    close exists::<real>(1/2);
    close exists('static);
    close backing::<T>(id.lft, cap)();
    close <Vec<T, A>>.own(t, v);
}

// The earlier allocator token suffices even for expiring storage.
// Return it untouched when it is unnecessary.
lem scoped_owner<T, A>(t: thread_id_t, v: Vec<T, A>)
    req Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*& [?f]lifetime_token(lft_of_type::<A>());
    ens <Vec<T, A>>.own(t, v) &*&
        if cap == 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft) {
            [f]lifetime_token(lft_of_type::<A>())
        } else { true };
{
    if cap == 0 || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft) {
        plain_owner(t, v);
    } else {
        Vec_inv();
        let r = lft_of_type::<A>();
        lifetime_token_inv(r);
        close support::<T>(id.lft, cap, r, f)();
        close exists(f);
        close exists(r);
        close backing::<T>(id.lft, cap)();
        close <Vec<T, A>>.own(t, v);
    }
}
