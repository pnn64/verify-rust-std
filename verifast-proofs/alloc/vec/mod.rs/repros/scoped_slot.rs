// Uses the VeriFast 26.10 borrow rules. See LICENSE-VeriFast.
// The vector lender retains both array ranges and storage support.
// Only the typed slot at the allocation lifetime enters the loan.
/*@
lem lend_slot<T, A>(t: thread_id_t, x: *Vec<T, A>, n: usize)
    nonghost_callers_only
    req request(?r, t, x, ?v, ?id, ?p, ?cap, n, ?spare, ?k, ?q, ?key) &*&
        *x |-> ?w &*& w.buf == v.buf &*& Vec(t, w, id, p, cap, n + 1) &*& 0 <= n &*& n < cap &*&
        array_at_lft_(id.lft, p + (n + 1), 0, tail(spare)) &*&
        points_to_at_lft(id.lft, p + n, ?value) &*& <T>.own(t, value);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
        full_borrow(k, tracked(t, id.lft, p + n, key));
{
    open request(r, t, x, v, id, p, cap, n, spare, k, q, key);
    let slot = p + n;
    let state = segment(t, x, v, id, p, cap, n, spare, key);
    let cell = tracked(t, id.lft, slot, key);
    ghost_cell_mutate(key, some(value));
    close tracked::<T>(t, id.lft, slot, key)();
    {
        pred Rest() =
            *x |-> w &*& Vec(t, w, id, p, cap, n + 1) &*&
            array_at_lft_(id.lft, slot + 1, 0, tail(spare));
        close Rest();
        produce_lem_ptr_chunk restore_full_borrow_(Rest, cell, state)() {
            open Rest();
            open tracked::<T>(t, id.lft, slot, key)();
            assert points_to_at_lft(id.lft, slot, ?later);
            assert [1/2]ghost_cell::<option<T>>(key, some(later));
            close segment::<T, A>(t, x, v, id, p, cap, n, spare, key)();
        } {
            close_full_borrow_strong_();
        }
    }
}

// The same permission can be turned into an ordinary Rust reference
// or used to track the value as it changes. Both operations consume it.
// No allocator, parent lifetime or call token occurs here.
pred active_slot<T>(storage: lifetime_t, k: lifetime_t, t: thread_id_t, p: *T, key: i32, value: T) =
    full_borrow(k, tracked(t, storage, p, key)) &*&
    [1/2]ghost_cell::<option<T>>(key, some(value)) &*&
    (std::mem::size_of::<T>() == 0 || lifetime_inclusion(k, storage)) == true;

lem activate_slot<T>(k: lifetime_t, storage: lifetime_t, cap: usize, r: lifetime_t, f: real,
                     t: thread_id_t, p: *T, key: i32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& cap > 0 &*& full_borrow(k, support::<T>(storage, cap, r, f)) &*&
        full_borrow(k, tracked(t, storage, p, key)) &*& [1/2]ghost_cell::<option<T>>(key, some(?value));
    ens [q]lifetime_token(k) &*& active_slot(storage, k, t, p, key, value);
{
    let b = support::<T>(storage, cap, r, f);
    if std::mem::size_of::<T>() == 0 {
        leak full_borrow(k, b);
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
    }
    close active_slot(storage, k, t, p, key, value);
}

lem as_reference<T>(k: lifetime_t, t: thread_id_t, p: *T, key: i32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& active_slot(?storage, k, t, p, key, ?value);
    ens [q]lifetime_token(k) &*& full_borrow(k, <T>.full_borrow_content(t, p));
{
    open active_slot(storage, k, t, p, key, value);
    forget_value(k, storage, t, p, key);
    if std::mem::size_of::<T>() == 0 {
        lend_zst(k, storage, t, p);
    } else {
        full_borrow_at_lft_to_full_borrow(k, storage, t, p);
    }
}

// One half of the reference fraction opens the loan. The other
// opens the typed storage until the new owner has been supplied.
pred replacing<T>(storage: lifetime_t, k: lifetime_t, t: thread_id_t, p: *T, key: i32, q: real) =
    close_full_borrow_token(tracked(t, storage, p, key), q/2, k) &*&
    close_lifetime_trade_token(?f, ?live, q/2, k) &*&
    (std::mem::size_of::<T>() == 0 || lifetime_inclusion(k, storage)) == true &*&
    live == (if std::mem::size_of::<T>() == 0 { k } else { storage }) &*&
    close_points_to_at_lft_token(1, live, p, f) &*& ghost_cell::<option<T>>(key, _);

lem access_slot<T>(k: lifetime_t, t: thread_id_t, p: *T, key: i32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& active_slot(?storage, k, t, p, key, ?value);
    ens replacing(storage, k, t, p, key, q) &*& *p |-> value &*& <T>.own(t, value);
{
    open active_slot(storage, k, t, p, key, value);
    open_full_borrow(q/2, k, tracked(t, storage, p, key));
    open tracked::<T>(t, storage, p, key)();
    assert ghost_cell::<option<T>>(key, some(value));
    let live = if std::mem::size_of::<T>() == 0 { k } else { storage };
    if std::mem::size_of::<T>() == 0 { move_zst_cell(storage, k, p); }
    let f = lifetime_token_trade(k, q/2, live);
    open_points_to_at_lft(p, f);
    close replacing(storage, k, t, p, key, q);
}

lem release_slot<T>(k: lifetime_t, t: thread_id_t, p: *T, key: i32)
    nonghost_callers_only
    req replacing(?storage, k, t, p, key, ?q) &*& *p |-> ?later &*& <T>.own(t, later);
    ens [q]lifetime_token(k) &*& active_slot(storage, k, t, p, key, later);
{
    open replacing(storage, k, t, p, key, q);
    assert close_lifetime_trade_token(?f, ?live, q/2, k);
    close_points_to_at_lft(p);
    lifetime_token_trade_back(f, live);
    if std::mem::size_of::<T>() == 0 { move_zst_cell(k, storage, p); }
    ghost_cell_mutate(key, some(later));
    close tracked::<T>(t, storage, p, key)();
    close_full_borrow(tracked(t, storage, p, key));
    close active_slot(storage, k, t, p, key, later);
}
@*/

// EXCHANGE
    // Take each owned input once. Only owned values cross the block.
    let mut input = Some(value);
    let mut pending = Some(replacement);
    let mut out = None;
    //@ let t = currentThread;
    //@ let supplied = value;
    //@ let next = replacement;
    {
        // Use the child's duration for the actual push call. The
        // parent loan will still be needed after the slot expires.
        //@ let_lft 's = k0;
        //@ close <std::option::Option<T>>.own(currentThread, Option::Some(next));
        //@ close <std::option::Option<T>>.own(currentThread, Option::None);
        //@ close <std::option::Option<T>>.own(currentThread, Option::None);
        let supplied_value = input.take().unwrap();
        match x.push_within_capacity/*@::<T, A, 's>@*/(supplied_value) {
            Err(original) => {
                //@ open <std::option::Option<T>>.own(currentThread, Option::Some(next));
                //@ assert n == cap;
                //@ vec::cancel(k0, currentThread, x);
                out = Some(original);
            }
            Ok(slot) => {
                //@ open <std::option::Option<T>>.own(currentThread, Option::Some(next));
                //@ assert n < cap && slot == p + n;
                // Lend a fraction for exactly the receiver lifetime.
                // No token leaves the call for static or zero-size storage.
                /*@
                if std::mem::size_of::<T>() != 0 && !lifetime_inclusion('static, id.lft) {
                    lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                }
                @*/
                //@ close vec::support::<T>(id.lft, cap, func_lft, 1/2)();
                //@ let guard = vec::support::<T>(id.lft, cap, func_lft, 1/2);
                //@ borrow(k0, guard);
                //@ vec::activate_slot(k0, id.lft, cap, func_lft, 1/2, t, slot, key);
                //@ assert vec::active_slot(id.lft, k0, t, slot, key, supplied);
                //@ vec::access_slot(k0, t, slot, key);
                //@ assert *slot |-> supplied;
                let original = core::mem::replace(slot, pending.take().unwrap());
                //@ vec::release_slot(k0, t, slot, key);
                //@ assert vec::active_slot(id.lft, k0, t, slot, key, next);
                //@ open vec::active_slot(id.lft, k0, t, slot, key, next);
                //@ leak full_borrow(k0, vec::tracked(t, id.lft, slot, key));
                out = Some(original);
            }
        }
    }
    // The full child fraction is back only after leaving the block.
    //@ assert [share]lifetime_token(k0);
    //@ recover_child('a, t, x);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    let original = out.take().unwrap();
    match pending.take() {
        Some(unused) => {
            //@ assert n == cap;
            Returned { original, popped: Some(unused) }
        }
        None => {
            //@ assert n < cap;
            //@ borrow_end(k0, vec::support::<T>(id.lft, cap, func_lft, 1/2));
            //@ open vec::support::<T>(id.lft, cap, func_lft, 1/2)();
            //@ assert lifetime_token(func_lft);
            //@ assert points_to_at_lft(id.lft, p + n, next);
