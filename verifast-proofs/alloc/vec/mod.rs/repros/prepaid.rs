// The lender keeps the claim throughout push, replacement and pop.
// The worker receives only the deposit. A full Vec needs neither.
// See LICENSE-VeriFast for the underlying borrow rules.
/*@
pred permit<T>(storage: lifetime_t, cap: usize, n: usize, tag: i32) =
    if n == cap { true } else { vec::deposit::<T>(storage, cap, tag)() };

pred retained<T>(storage: lifetime_t, cap: usize, n: usize, r: lifetime_t, q: real, tag: i32) =
    if n == cap {
        [q]lifetime_token(r)
    } else {
        vec::claim::<T>(storage, cap, r, q, tag) &*&
        if vec::needs_token::<T>(storage, cap) { true } else { [q]lifetime_token(r) }
    };

lem prepare<T>(storage: lifetime_t, cap: usize, n: usize, r: lifetime_t, q: real) -> i32
    nonghost_callers_only
    req [q]lifetime_token(r) &*&
        (n == cap || !vec::needs_token::<T>(storage, cap) || lifetime_inclusion(r, storage)) == true;
    ens permit::<T>(storage, cap, n, result) &*& retained::<T>(storage, cap, n, r, q, result);
{
    if n == cap {
        close permit::<T>(storage, cap, n, 0);
        close retained::<T>(storage, cap, n, r, q, 0);
        return 0;
    }
    let tag = vec::reserve::<T>(storage, cap, r, q);
    close permit::<T>(storage, cap, n, tag);
    close retained::<T>(storage, cap, n, r, q, tag);
    return tag;
}

lem settle<T>(storage: lifetime_t, cap: usize, n: usize, r: lifetime_t, q: real, tag: i32)
    nonghost_callers_only
    req permit::<T>(storage, cap, n, tag) &*& retained::<T>(storage, cap, n, r, q, tag);
    ens [q]lifetime_token(r);
{
    open retained::<T>(storage, cap, n, r, q, tag);
    open permit::<T>(storage, cap, n, tag);
    if n != cap {
        vec::redeem::<T>(storage, cap, r, q, tag);
    }
}
@*/

// SAFETY: p must point to an exclusively borrowed Vec<T, A> for 's.
// The checked interface supplies that loan and the duration of the call.
// The only caller uses V = Vec<T, A>.
unsafe fn perform<'s, T, A: Allocator + 's, V>(p: *mut V, value: T, replacement: T) -> (T, T)
// CONTRACT
/*@
safety_proof {
    let t = currentThread;
    let x = p as *Vec<T, A>;
    open plain::<'s, T, A, V>(t, p);
    let receiver = contents::<T, A>(t, x);
    open_full_borrow(1/4, 's, receiver);
    open contents::<T, A>(t, x)();
    // RESTORE
    settle::<T>(aid0.lft, cap0, n0, 's, 1/8, tag);
    assert [1/4]lifetime_token('s);
    close contents::<T, A>(t, x)();
    close_full_borrow(receiver);
    leak full_borrow('s, receiver);
    assert [1/2]lifetime_token('s);
}
@*/
{
    // SAFETY: the interface supplies a pointer to a Vec of this type.
    let (ptr, first, second): (*mut Vec<T, A>, T, T) =
        unsafe { recast/*@::<V, Vec<T, A>, T>@*/(p, value, replacement) };
    // SAFETY: the proof supplies exclusive access to the header and buffer.
    let items = keep_prefix/*@::<T, A, 's>@*/(unsafe { &mut *ptr }, first, second);
    // SAFETY: the exact result contract guarantees Some on both paths.
    unsafe { unpack(items.original, items.popped) }
}
