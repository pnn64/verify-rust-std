// Separate the lender's right to repayment from the storage available
// to the borrower. Both hide the amount. Only the tag connects them.
// See LICENSE-VeriFast for the underlying lifetime and ghost cell rules.
/*@
pred_ctor deposit<T>(storage: lifetime_t, cap: usize, tag: i32)() =
    [1/2]ghost_cell::<real>(tag, ?f) &*& support::<T>(storage, cap, f)();

pred claim<T>(storage: lifetime_t, cap: usize, r: lifetime_t, q: real, tag: i32) =
    [1/2]ghost_cell::<real>(tag, ?f) &*& trade::<T>(storage, cap, r, q, f);

lem reserve<T>(storage: lifetime_t, cap: usize, r: lifetime_t, q: real) -> i32
    nonghost_callers_only
    req if needs_token::<T>(storage, cap) { lifetime_inclusion(r, storage) == true &*& [q]lifetime_token(r) } else { true };
    ens claim::<T>(storage, cap, r, q, result) &*& deposit::<T>(storage, cap, result)();
{
    fund::<T>(storage, cap, r, q);
    assert trade::<T>(storage, cap, r, q, ?f);
    let tag = create_ghost_cell(f);
    close deposit::<T>(storage, cap, tag)();
    close claim::<T>(storage, cap, r, q, tag);
    return tag;
}

lem redeem<T>(storage: lifetime_t, cap: usize, r: lifetime_t, q: real, tag: i32)
    nonghost_callers_only
    req claim::<T>(storage, cap, r, q, tag) &*& deposit::<T>(storage, cap, tag)();
    ens if needs_token::<T>(storage, cap) { [q]lifetime_token(r) } else { true };
{
    open deposit::<T>(storage, cap, tag)();
    assert [1/2]ghost_cell::<real>(tag, ?actual);
    open claim::<T>(storage, cap, r, q, tag);
    assert trade::<T>(storage, cap, r, q, ?expected);
    assert actual == expected;
    ghost_cell_leak::<real>(tag);
    repay::<T>(storage, cap, r, q);
}

// This is the permission left behind when the reference is issued.
// It records the amount even for a zero-sized element.
pred_ctor held_for<T>(storage: lifetime_t, p: *T, tag: i32)() =
    [1/2]ghost_cell::<real>(tag, ?f) &*& receipt::<T>(storage, p, f)();
@*/
