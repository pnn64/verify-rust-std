// A single call through an existing mutable reference. No lifetime
// token or allocation data is stored in the Rust value. The marker keeps
// the view local to the thread. See LICENSE-VeriFast for the borrow rules.
#[repr(transparent)]
struct Entry<'a, T, A: Allocator> {
    ptr: &'a mut Vec<T, A>,
    local: PhantomData<*mut ()>,
}

/*@
fix need<T>(storage: lifetime_t, n: usize, cap: usize) -> lifetime_t {
    if n == cap || std::mem::size_of::<T>() == 0 { 'static } else { storage }
}

// The state and the caller each hold half the same cell. The record
// belongs to a single borrow and never enters ordinary Vec ownership.
pred_ctor recorded<T, A>(t: thread_id_t, x: *Vec<T, A>, key: i32)() =
    *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
    array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
    array_at_lft_(id.lft, p + n, cap - n, _) &*&
    [1/2]ghost_cell::<lifetime_t>(key, need::<T>(id.lft, n, cap));

pred<'a, T, A> <Entry<'a, T, A>>.own(t, e) =
    exists::<i32>(?key) &*& full_borrow('a, recorded(t, e.ptr, key)) &*&
    [1/2]ghost_cell::<lifetime_t>(key, ?r) &*& lifetime_inclusion('a, r) == true;

lem Entry_own_mono<'a0, 'a1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Entry_own::<'a0, T, A>(?t, ?e) &*&
        lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        Entry_own::<'a1, T, A>(t, Entry::<'a1, T, A> { ptr: e.ptr as *_ });
{
    open Entry_own::<'a0, T, A>(t, e);
    assert exists::<i32>(?key);
    assert [1/2]ghost_cell::<lifetime_t>(key, ?r);
    lifetime_inclusion_trans('a1, 'a0, r);
    full_borrow_mono('a0, 'a1, recorded(t, e.ptr, key));
    close Entry_own::<'a1, T, A>(t, Entry::<'a1, T, A> { ptr: e.ptr as *_ });
}

// Open the same ordinary borrow as keep_prefix. The inverse works
// even if the operation changed the length and thus the required lifetime.
lem record_open<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, contents::<T, A>(t, x), ?q) &*&
        *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _);
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<lifetime_t>(?key, need::<T>(id.lft, n, cap)) &*&
        full_borrow(k, recorded(t, x, key)) &*&
        lifetime_inclusion(lft_of_type::<A>(), need::<T>(id.lft, n, cap)) == true &*&
        (if n == cap || std::mem::size_of::<T>() == 0 || lifetime_inclusion(k, id.lft) { lifetime_inclusion(k, need::<T>(id.lft, n, cap)) } else { true }) == true;
{
    vec::Vec_inv();
    if n == cap || std::mem::size_of::<T>() == 0 {
        vec::static_outlives(k);
        vec::static_outlives(lft_of_type::<A>());
    }
    let key = create_ghost_cell(need::<T>(id.lft, n, cap));
    let state = recorded(t, x, key);
    close recorded::<T, A>(t, x, key)();
    produce_lem_ptr_chunk restore_full_borrow_(True, state, contents(t, x))() {
        open True();
        open recorded::<T, A>(t, x, key)();
        ghost_cell_leak::<lifetime_t>(key);
        close contents::<T, A>(t, x)();
    } {
        close True();
        close_full_borrow_strong_();
    }
}

lem begin_entry<'a, T, A>(t: thread_id_t, e: Entry<'a, T, A>)
    nonghost_callers_only
    req [?q]lifetime_token('a) &*& Entry_own::<'a, T, A>(t, e);
    ens ghost_cell::<lifetime_t>(?key, ?r) &*& close_full_borrow_token_strong_('a, recorded(t, e.ptr, key), q) &*&
        *e.ptr |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, ?ss) &*&
        r == need::<T>(id.lft, n, cap) &*&
        (n == cap || std::mem::size_of::<T>() == 0 || lifetime_inclusion('a, id.lft)) == true;
{
    open Entry_own::<'a, T, A>(t, e);
    open exists::<i32>(?key);
    open_full_borrow_strong_('a, recorded(t, e.ptr, key));
    open recorded::<T, A>(t, e.ptr, key)();
}

// The closing right and both halves are linear. A removed last
// element may turn a full vector into one with expiring spare storage.
lem finish_entry<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>, key: i32)
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, recorded(t, x, key), ?q) &*&
        *x |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*& ghost_cell::<lifetime_t>(key, _);
    ens [q]lifetime_token(k);
{
    ghost_cell_mutate(key, need::<T>(id.lft, n, cap));
    close recorded::<T, A>(t, x, key)();
    ghost_cell_leak::<lifetime_t>(key);
    let whole = recorded(t, x, key);
    produce_lem_ptr_chunk restore_full_borrow_(True, whole, whole)() {
        open True();
    } {
        close True();
        close_full_borrow_strong_();
        leak full_borrow(k, whole);
    }
}
@*/

// Both functions use the public one-slot contracts. The driver
// inserts the full postconditions as assertions in each prototype.
//@ use std::result::Result;

fn offer<'a, T, A: Allocator>(e: Entry<'a, T, A>, value: T) -> Result<&'a mut T, T>
// PUSH_CONTRACT
/*@
safety_proof {
    let x = e.ptr;
    let t = _t;
    begin_entry::<'a, T, A>(t, e);
    assert ghost_cell::<lifetime_t>(?key, _);
    assert *x |-> ?v0;
    assert Vec(t, v0, ?id, ?p, ?cap, ?n);
    vec::Vec_inv();
    assert array_at_lft(id.lft, p, n, ?xs);
    assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
    vec::split_spare(id.lft, p, n, cap);
    let outcome = call();
    match outcome {
        unwinding => {
            vec::join_spare(id.lft, p, n, cap);
            PUSH_UNWIND
            vec::restore_header(x, 1, v0);
            finish_entry('a, t, x, key);
        }
        returning(ret) => {
            if n == cap {
                vec::join_spare(id.lft, p, n, cap);
            } else {
                open array_at_lft_(id.lft, p + (n + 1), 0, _);
                open vec::saved_tail(id.lft, p, n, cap, _);
            }
            PUSH_RETURN
            if n == cap {
                finish_entry('a, t, x, key);
            } else {
                assert (lifetime_inclusion('a, id.lft) || std::mem::size_of::<T>() == 0) == true;
                let ptr = p + n;
                ghost_cell_mutate(key, need::<T>(id.lft, n + 1, cap));
                close full_borrow_content_at_lft::<T>(id.lft, t, ptr)();
                {
                    pred Rest() =
                        *x |-> w &*& Vec(t, w, id, p, cap, n + 1) &*&
                        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(t)) &*&
                        array_at_lft_(id.lft, p + (n + 1), cap - (n + 1), tail(spare)) &*&
                        [1/2]ghost_cell::<lifetime_t>(key, need::<T>(id.lft, n + 1, cap));
                    close Rest();
                    ghost_cell_leak::<lifetime_t>(key);
                    let cell = full_borrow_content_at_lft(id.lft, t, ptr);
                    produce_lem_ptr_chunk restore_full_borrow_(Rest, cell, recorded(t, x, key))() {
                        open Rest();
                        open full_borrow_content_at_lft::<T>(id.lft, t, ptr)();
                        assert points_to_at_lft(id.lft, ptr, ?later);
                        vec::Vec_inv();
                        vec::append_slot(id.lft, p, n);
                        close own::<T>(t)(later);
                        close foreach::<T>(nil, own(t));
                        close foreach([later], own(t));
                        foreach_append(xs, [later]);
                        close recorded::<T, A>(t, x, key)();
                    } {
                        close_full_borrow_strong_();
                    }
                }
                if std::mem::size_of::<T>() == 0 {
                    vec::lend_zst('a, id.lft, t, ptr);
                } else {
                    full_borrow_at_lft_to_full_borrow('a, id.lft, t, ptr);
                }
                close_ref_mut_own::<'a, T>(t, ptr);
            }
            close <std::result::Result<&'a mut T, T>>.own(t, ret);
        }
    }
}
@*/
{
    e.ptr.push_within_capacity/*@::<T, A, 'a>@*/(value)
}

fn take_last<'a, T, A: Allocator>(e: Entry<'a, T, A>) -> Option<T>
// POP_CONTRACT
/*@
safety_proof {
    let x = e.ptr;
    let t = _t;
    begin_entry::<'a, T, A>(t, e);
    assert ghost_cell::<lifetime_t>(?key, _);
    assert *x |-> ?v0;
    assert Vec(t, v0, ?id, ?p, ?cap, ?n);
    vec::Vec_inv();
    assert array_at_lft(id.lft, p, n, ?xs);
    assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
    vec::split_last(t, id.lft, p, n);
    let outcome = call();
    match outcome {
        returning(ret) => {
            if n != 0 { vec::put_spare(id.lft, p, n, cap); }
            POP_RETURN
            close <std::option::Option<T>>.own(t, ret);
        }
        unwinding => {
            vec::rejoin_last(t, id.lft, p, n, xs);
            POP_UNWIND
            vec::restore_header(header, 1/2, shorter);
            end_ref_readonly(header);
            vec::retire_last(t, id.lft, p, n, cap);
            open Vec(t, v0, id, p, cap, n);
            close Vec(t, shorter, id, p, cap, n - 1);
        }
    }
    finish_entry('a, t, x, key);
}
@*/
{
    e.ptr.pop()
}

/*@
// Start from an arbitrary closed ordinary loan. The operation has
// access for the allocator type lifetime. There is no claim here that
// the whole original receiver lifetime is covered.
lem record_closed<T, A>(k: lifetime_t, t: thread_id_t, x: *Vec<T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, contents::<T, A>(t, x));
    ens [q]lifetime_token(k) &*& [1/2]ghost_cell::<lifetime_t>(?key, ?r) &*&
        full_borrow(k, recorded(t, x, key)) &*& lifetime_inclusion(lft_of_type::<A>(), r) == true;
{
    open_full_borrow_strong_(k, contents::<T, A>(t, x));
    open contents::<T, A>(t, x)();
    record_open(k, t, x);
}

// The borrow can be used at any shorter duration covered by the
// allocator. The receiver lifetime and storage lifetime need not agree.
lem local_entry<'b, T, A>(k: lifetime_t, t: thread_id_t, e: Entry<'b, T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, contents::<T, A>(t, e.ptr)) &*&
        lifetime_inclusion('b, k) == true &*& lifetime_inclusion('b, lft_of_type::<A>()) == true;
    ens [q]lifetime_token(k) &*& Entry_own::<'b, T, A>(t, e);
{
    record_closed(k, t, e.ptr);
    assert [1/2]ghost_cell::<lifetime_t>(?key, ?r);
    lifetime_inclusion_trans('b, lft_of_type::<A>(), r);
    full_borrow_mono(k, 'b, recorded(t, e.ptr, key));
    close exists(key);
    close Entry_own::<'b, T, A>(t, e);
}

// At capacity, including nonempty expiring allocations, the whole
// incoming lifetime works without any allocator or storage bound.
lem same_duration<'a, T, A>(t: thread_id_t, e: Entry<'a, T, A>)
    nonghost_callers_only
    req close_full_borrow_token_strong_('a, contents::<T, A>(t, e.ptr), ?q) &*&
        *e.ptr |-> ?v &*& Vec(t, v, ?id, ?p, ?cap, ?n) &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(t)) &*&
        array_at_lft_(id.lft, p + n, cap - n, _) &*&
        (n == cap || std::mem::size_of::<T>() == 0 || lifetime_inclusion('static, id.lft) ||
            lifetime_inclusion('a, id.lft)) == true;
    ens [q]lifetime_token('a) &*& Entry_own::<'a, T, A>(t, e);
{
    if lifetime_inclusion('static, id.lft) {
        vec::static_outlives('a);
        lifetime_inclusion_trans('a, 'static, id.lft);
    }
    record_open('a, t, e.ptr);
    assert [1/2]ghost_cell::<lifetime_t>(?key, _);
    close exists(key);
    close Entry_own::<'a, T, A>(t, e);
}
@*/

// Bind the child lifetime at the call without giving the caller
// a second Vec ownership predicate. This private helper uses only
// the ordinary closed loan, the child token and its coverage by A.
unsafe fn observe<'s, T, A: Allocator>(x: &'s mut Vec<T, A>) -> usize
/*@
req [?q]lifetime_token('s) &*& full_borrow('s, contents::<T, A>(currentThread, x)) &*&
    lifetime_inclusion('s, lft_of_type::<A>()) == true;
@*/
//@ ens [q]lifetime_token('s) &*& result <= std::mem::MAX_SLICE_LEN::<T>();
//@ on_unwind_ens false;
{
    let e = Entry { ptr: x, local: PhantomData };
    //@ let t = currentThread;
    //@ local_entry::<'s, T, A>('s, t, e);
    //@ begin_entry::<'s, T, A>(t, e);
    //@ assert ghost_cell::<lifetime_t>(?key, _);
    //@ vec::Vec_inv();
    let y = e.ptr;
    //@ assert *y |-> ?v;
    //@ open Vec(t, v, ?id, ?p, ?cap, ?len);
    //@ close Vec(t, v, id, p, cap, len);
    //@ let r = precreate_ref(y);
    //@ init_ref_readonly(r, 1/2);
    let n = y.len();
    //@ end_ref_readonly(r);
    //@ assert n == len;
    //@ finish_entry('s, t, y, key);
    n
}

// The ordinary caller can always prepare and consume an Entry for
// a local reborrow. Return the original loan, including its identity,
// after observing the prepared receiver through the checked len accessor.
fn inspect<'a, T, A: Allocator>(view: Loan<'a, T, A>) -> Returned<Loan<'a, T, A>, usize>
/*@
req full_borrow('a, contents::<T, A>(currentThread, view.ptr));
@*/
/*@
ens full_borrow('a, contents::<T, A>(currentThread, view.ptr)) &*&
    result.original.ptr == view.ptr &*& result.popped <= std::mem::MAX_SLICE_LEN::<T>();
@*/
//@ on_unwind_ens false;
/*@
safety_proof {
    open <Loan<'a, T, A>>.own(_t, view);
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <Loan<'a, T, A>>.own(_t, pair.original);
            close usize_own(_t, pair.popped);
            close <returned::Returned<Loan<'a, T, A>, usize>>.own(_t, pair);
        }
        unwinding => {}
    }
}
@*/
{
    let n;
    //@ let t = currentThread;
    //@ let parent = contents::<T, A>(t, view.ptr);
    //@ let local = begin_lifetime();
    //@ let k = lifetime_intersection(func_lft, local);
    //@ close_lifetime_intersection_token(1, func_lft, local);
    //@ lifetime_inclusion_trans(k, func_lft, 'a);
    //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<A>());
    //@ reborrow(k, 'a, parent);
    {
        //@ let_lft 's = k;
        // SAFETY: The child borrow has just been established and is
        // included in this call and in the type lifetime of A.
        n = unsafe { observe/*@::<T, A, 's>@*/(&mut *view.ptr) };
    }
    //@ open_lifetime_intersection_token(1, func_lft, local);
    //@ end_lifetime(local);
    //@ lifetime_intersection_symm(func_lft, local);
    //@ close_lifetime_intersection_dead_token(local, func_lft);
    //@ end_reborrow(k, 'a, parent);
    Returned { original: view, popped: n }
}
