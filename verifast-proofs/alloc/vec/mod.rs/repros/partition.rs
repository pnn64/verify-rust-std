// Ghost adapters for the public one-slot proofs. The caller retains
// both the initialized prefix and every spare slot after the first.
// Adapted from the array and Vec proofs in VeriFast (LICENSE-VeriFast).
/*@
// Keep the tail wrapped until the method has returned its own segment.
// In particular, equal addresses at zero stride do not imply equal lists.
pred saved_tail<T>(k: lifetime_t, p: *T, n: usize, cap: usize, rest: list<option<T>>) =
    if n == cap { rest == nil } else {
        array_at_lft_(k, p + (n + 1), cap - (n + 1), rest)
    };

lem split_spare<T>(k: lifetime_t, p: *T, n: usize, cap: usize)
    req 0 <= n &*& n <= cap &*& array_at_lft_(k, p + n, cap - n, ?ss);
    ens array_at_lft_(k, p + n, if n == cap { 0 } else { 1 }, if n == cap { ss } else { [head(ss)] }) &*&
        saved_tail(k, p, n, cap, if n == cap { nil } else { tail(ss) }) &*&
        (n == cap || ss == cons(head(ss), tail(ss))) == true;
{
    if n == cap {
        close saved_tail(k, p, n, cap, nil);
    } else {
        open array_at_lft_(k, p + n, cap - n, ss);
        close saved_tail(k, p, n, cap, tail(ss));
        close array_at_lft_(k, p + (n + 1), 0, nil);
        close array_at_lft_(k, p + n, 1, [head(ss)]);
    }
}

lem join_spare<T>(k: lifetime_t, p: *T, n: usize, cap: usize)
    req 0 <= n &*& n <= cap &*&
        array_at_lft_(k, p + n, if n == cap { 0 } else { 1 }, ?first) &*& saved_tail(k, p, n, cap, ?rest);
    ens array_at_lft_(k, p + n, cap - n, if n == cap { first } else { cons(head(first), rest) });
{
    if n == cap {
        open saved_tail(k, p, n, cap, rest);
    } else {
        open array_at_lft_(k, p + n, 1, first);
        open array_at_lft_(k, p + (n + 1), 0, _);
        open saved_tail(k, p, n, cap, rest);
        close array_at_lft_(k, p + n, cap - n, _);
    }
}

// Split the last cell and exactly its owner. The spare range is
// independent, even when it starts at the same address.
lem split_last<T>(t: thread_id_t, k: lifetime_t, p: *T, n: usize)
    req 0 <= n &*& array_at_lft(k, p, n, ?xs) &*& foreach(xs, own(t));
    ens array_at_lft(k, p, if n == 0 { 0 } else { n - 1 }, if n == 0 { xs } else { take(n - 1, xs) }) &*&
        foreach(if n == 0 { xs } else { take(n - 1, xs) }, own(t)) &*&
        final_input(t, k, p, n, if n == 0 { nil } else { [nth(n - 1, xs)] });
{
    if n == 0 {
        close final_input(t, k, p, 0, nil);
    } else {
        array_at_lft_split(p, n - 1);
        foreach_split(xs, own(t), n - 1);
        drop_n_plus_one(n - 1, xs);
        open array_at_lft(k, p + (n - 1), 1, _);
        open array_at_lft(k, p + n, 0, _);
        open foreach(drop(n - 1, xs), own(t));
        open own::<T>(t)(nth(n - 1, xs));
        open foreach::<T>(nil, own(t));
        close final_input(t, k, p, n, [nth(n - 1, xs)]);
    }
}

lem put_spare<T>(k: lifetime_t, p: *T, n: usize, cap: usize)
    req 0 < n &*& n <= cap &*& pointer_within_limits(p + (n - 1)) == true &*&
        points_to_at_lft_(k, p + (n - 1), some(?last)) &*&
        array_at_lft_(k, p + n, cap - n, ?ss);
    ens array_at_lft_(k, p + (n - 1), cap - (n - 1), cons(some(last), ss));
{
    close array_at_lft_(k, p + (n - 1), cap - (n - 1), _);
}

// On the modeled unwind after the length decrement the slot is
// untouched. Return its owner separately for the caller's cleanup.
lem retire_input<T>(t: thread_id_t, k: lifetime_t, p: *T, n: usize, limit: usize)
    req 0 < n &*& n <= limit &*& pointer_within_limits(p + (n - 1)) == true &*&
        final_input(t, k, p, n, ?last) &*&
        array_at_lft_(k, p + n, limit - n, ?spare);
    ens array_at_lft_(k, p + (n - 1), limit - (n - 1), cons(some(head(last)), spare)) &*&
        <T>.own(t, head(last));
{
    open final_input(t, k, p, n, last);
    open points_to_at_lft(k, p + (n - 1), _);
    put_spare(k, p, n, limit);
}
@*/

/*@
// A pop unwind precedes the read. Rebuild the old initialized range
// before checking the full-vector unwind contract at the call site.
lem rejoin_last<T>(t: thread_id_t, k: lifetime_t, p: *T, n: usize, xs: list<T>)
    req 0 < n &*& n <= usize::MAX &*& n == length(xs) &*& pointer_within_limits(p + n) == true &*&
        array_at_lft(k, p, n - 1, take(n - 1, xs)) &*& foreach(take(n - 1, xs), own(t)) &*&
        final_input(t, k, p, n, [nth(n - 1, xs)]);
    ens array_at_lft(k, p, n, xs) &*& foreach(xs, own(t));
{
    open final_input(t, k, p, n, [nth(n - 1, xs)]);
    append_slot(k, p, n - 1);
    let last = nth(n - 1, xs);
    close own::<T>(t)(last);
    close foreach::<T>(nil, own(t));
    close foreach([last], own(t));
    foreach_append(take(n - 1, xs), [last]);
    drop_n_plus_one(n - 1, xs);
    append_take_drop_n(xs, n - 1);
}
@*/
