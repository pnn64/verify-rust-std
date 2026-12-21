// Appended to the temporary Vec module. Use the exact ordinary ownership
// formula from the main proof. The provider keeps the closing tokens
// outside the direct array permissions used by the two methods.
/*@
ORDINARY

lem split_at_prefix<T>(xs: list<T>, tail_: list<option<T>>)
    req true;
    ens take(length(xs), append(map(some, xs), tail_)) == map(some, xs) &*&
        drop(length(xs), append(map(some, xs), tail_)) == tail_;
{
    match xs {
        nil => {}
        cons(x, rest) => { split_at_prefix(rest, tail_); }
    }
}

pred suspended<T>(k: lifetime_t, backing: lifetime_t, p: *T, cap: usize) =
    close_array_at_lft_token(1, backing, p, cap, ?q) &*& close_lifetime_trade_token(q, backing, 1/2, k);

// Convert the initialized prefix to optional values before joining.
// Opening the whole buffer keeps the closing token independent of len.
lem activate<T>(k: lifetime_t, backing: lifetime_t, p: *T, n: usize, cap: usize)
    nonghost_callers_only
    req [1/2]lifetime_token(k) &*& lifetime_inclusion(k, backing) == true &*& n <= cap &*&
        array_at_lft(backing, p, n, ?xs) &*& array_at_lft_(backing, p + n, cap - n, ?spare);
    ens suspended(k, backing, p, cap) &*& array(p, n, xs) &*& array_(p + n, cap - n, spare);
{
    let q = lifetime_token_trade(k, 1/2, backing);
    array_at_lft_to_array_at_lft_(p);
    array_at_lft__join(p);
    open_array_at_lft_(p, q);
    close suspended(k, backing, p, cap);
    array__split(p, n);
    split_at_prefix(xs, spare);
    array__to_array(p, xs);
}

// The new split and the new contents need not match the entry state.
lem release<T>(k: lifetime_t, backing: lifetime_t, p: *T, n: usize, cap: usize)
    nonghost_callers_only
    req suspended(k, backing, p, cap) &*& n <= cap &*&
        array(p, n, ?xs) &*& array_(p + n, cap - n, ?spare);
    ens [1/2]lifetime_token(k) &*&
        array_at_lft(backing, p, n, xs) &*& array_at_lft_(backing, p + n, cap - n, spare);
{
    open suspended(k, backing, p, cap);
    assert close_array_at_lft_token(1, backing, p, cap, ?q);
    array_to_array_(p);
    array__join(p);
    close_array_at_lft_(p);
    lifetime_token_trade_back(q, backing);
    array_at_lft__split(p, n);
    split_at_prefix(xs, spare);
    array_at_lft__to_array_at_lft(p, xs);
}
@*/
