// Test-only owner. Its Drop method runs the existing safe round trip
// before Rust drops the fields. See LICENSE-VeriFast for the underlying
// vector proof and repros/pending.py for the two checked declarations.
use crate::alloc::Allocator;
use crate::indexed::Vec;
use crate::returned::Returned;
//@ use std::option::Option;
//@ use indexed::Vec;

// The default share rule for a direct Option field is unavailable
// on the pinned release. A generic field gets structural ownership.
pub struct Inputs<P> {
    pub inner: P,
}

pub struct Pending<'r, T, A: Allocator> {
    pub vec: Vec<'r, T, A>,
    pub pair: Inputs<Option<Returned<T, T>>>,
}

impl<'r, T, A: Allocator> Drop for Pending<'r, T, A> {
    fn drop(&mut self)
    /*@
    req ghost_cell::<bool>(?status, false) &*& thread_token(currentThread) &*&
        pointer_within_limits(&(*self).pair) == true &*&
        *(&(*self).vec) |-> ?v &*& Vec(currentThread, v, ?id, ?p, ?cap, ?n) &*& v.len == n &*&
        array_at_lft(id.lft, p, n, ?xs) &*& foreach(xs, own(currentThread)) &*&
        array_at_lft_(id.lft, p + n, cap - n, ?spare) &*&
        *(&(*self).pair.inner) |-> ?input &*& <std::option::Option<returned::Returned<T, T>>>.own(currentThread, input);
    @*/
    /*@
    ens thread_token(currentThread) &*&
        *(&(*self).vec) |-> ?w &*& w.len == n &*& w.buf == v.buf &*& Vec(currentThread, w, id, p, cap, n) &*&
        array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
        array_at_lft_(id.lft, p + n, cap - n, ?rest) &*&
        *(&(*self).pair.inner) |-> Option::None &*& ghost_cell::<bool>(status, input != Option::None) &*&
        match input {
            Option::None => rest == spare,
            Option::Some(args) => rest == if n == cap { spare } else { cons(some(args.popped), tail(spare)) }
        };
    @*/
    /*@
    on_unwind_ens *(&(*self).pair.inner) |-> Option::None &*& input == Option::Some(?args) &*&
        ghost_cell::<bool>(status, ?done) &*& if done {
            thread_token(currentThread) &*&
            *(&(*self).vec) |-> ?w &*& w.len == n &*& w.buf == v.buf &*& Vec(currentThread, w, id, p, cap, n) &*&
            array_at_lft(id.lft, p, n, xs) &*& foreach(xs, own(currentThread)) &*&
            array_at_lft_(id.lft, p + n, cap - n, ?rest) &*&
            rest == if n == cap { spare } else { cons(some(args.popped), tail(spare)) }
        } else {
            // ROUND_TRIP_FAILURE
        };
    @*/
    /*@
    safety_proof {
        let t = _t;
        let x = &(*self).vec;
        open Pending_full_borrow_content::<'r, T, A>(t, self)();
        open <Pending<'r, T, A>>.own(t, ?start);
        open <Inputs<std::option::Option<returned::Returned<T, T>>>>.own(t, start.pair);
        points_to_limits(&(*self).pair);
        open_points_to(&(*self).pair);
        open <indexed::Vec<'r, T, A>>.own(t, start.vec);
        open Vec(t, start.vec, ?id, ?p, ?cap, ?n);
        close Vec(t, start.vec, id, p, cap, n);
        assert array_at_lft(id.lft, p, n, ?xs);
        assert array_at_lft_(id.lft, p + n, cap - n, ?spare);
        // False until the pair has been returned. The cell exists
        // only in the proof. Neither argument is retained here.
        let status = create_ghost_cell(false);
        let outcome = call();
        match outcome {
            returning(unit) => {}
            unwinding => {
                assert start.pair.inner == Option::Some(?items);
                assert ghost_cell::<bool>(status, ?ok);
                // A panic while dropping the pair already has a whole
                // vector. Only the two earlier exits need header recovery.
                if !ok {
                    close indexed::failed::<'r, T, A>(t, x, start.vec, id, p, cap, n, xs, spare, items.popped);
                    indexed::recover::<'r, T, A>(t, x);
                }
            }
        }
        close <std::option::Option<returned::Returned<T, T>>>.own(t, Option::None);
        ghost_cell_leak::<bool>(status);
        close_points_to(&(*self).pair);
        assert *(&(*self).pair) |-> ?after;
        close <Inputs<std::option::Option<returned::Returned<T, T>>>>.own(t, after);
        assert *x |-> ?last;
        assert last.len == n && last.buf == start.vec.buf;
        assert Vec(t, last, id, p, cap, n);
        assert array_at_lft(id.lft, p, n, xs);
        assert foreach(xs, own(t));
        close <indexed::Vec<'r, T, A>>.own(t, last);
    }
    @*/
    {
        //@ points_to_limits(&(*self).vec);
        //@ open <std::option::Option<returned::Returned<T, T>>>.own(currentThread, input);
        /*@ match input {
            Option::None => {}
            Option::Some(items) => { open <returned::Returned<T, T>>.own(currentThread, items); }
        } @*/
        match self.pair.inner.take() {
            None => {}
            Some(args) => {
                let out = crate::indexed_client::round_trip/*@::<T, A, 'r, 'r>@*/(
                    &mut self.vec, args.original, args.popped,
                );
                core::mem::drop(out);
            }
        }
    }
}

fn package<'r, T, A: Allocator>(vec: Vec<'r, T, A>, value: T, replacement: T) -> Pending<'r, T, A>
/*@
req <indexed::Vec<'r, T, A>>.own(currentThread, vec) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens <Pending<'r, T, A>>.own(currentThread, result) &*& result.vec == vec &*&
    result.pair.inner == Option::Some(returned::Returned::<T, T> { original: value, popped: replacement });
@*/
//@ on_unwind_ens false;
{
    let job = Pending {
        vec,
        pair: Inputs { inner: Some(Returned { original: value, popped: replacement }) },
    };
    //@ let items = returned::Returned::<T, T> { original: value, popped: replacement };
    //@ close <returned::Returned<T, T>>.own(currentThread, items);
    //@ close <std::option::Option<returned::Returned<T, T>>>.own(currentThread, Option::Some(items));
    //@ let field = Inputs::<std::option::Option<returned::Returned<T, T>>> { inner: Option::Some(items) };
    //@ close <Inputs<std::option::Option<returned::Returned<T, T>>>>.own(currentThread, field);
    //@ close <Pending<'r, T, A>>.own(currentThread, job);
    job
}

fn owned<'r, T, A: Allocator>(vec: Vec<'r, T, A>, value: T, replacement: T)
/*@
req thread_token(currentThread) &*& <indexed::Vec<'r, T, A>>.own(currentThread, vec) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    drop_job(package/*@::<T, A, 'r>@*/(vec, value, replacement))
}

// Pass the owner to the pinned explicit drop contract. Its unwind
// outcome must propagate out of this function.
fn drop_job<P>(job: P)
//@ req thread_token(currentThread) &*& <P>.own(currentThread, job);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    core::mem::drop(job)
}

// Construction from initialized parts needs a name for the allocator
// lifetime. Only the indexed version includes the following client.
pub struct Parts<B, T> {
    pub buf: B,
    pub n: usize,
    pub value: T,
    pub replacement: T,
}

unsafe fn launch<'r, T, A: Allocator + 'r>(args: Parts<crate::raw_vec::RawVec<T, A>, T>)
/*@
req thread_token(currentThread) &*& lifetime_inclusion('r, lft_of_type::<A>()) == true &*&
    indexed::parts(currentThread, args.buf, args.n) &*&
    <T>.own(currentThread, args.value) &*& <T>.own(currentThread, args.replacement);
@*/
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    let Parts { buf, n, value, replacement } = args;
    // SAFETY: parts owns the RawVec, initialized prefix and spare
    // storage. The length is legal and the allocator outlives 'r.
    let x = unsafe { crate::indexed::assemble/*@::<'r, T, A>@*/(buf, n) };
    owned/*@::<T, A, 'r>@*/(x, value, replacement);
}

unsafe fn construct<T, A: Allocator>(input: &mut Option<Parts<crate::raw_vec::RawVec<T, A>, T>>)
/*@
req thread_token(currentThread) &*& *input |-> Option::Some(?v) &*&
    indexed::parts(currentThread, v.buf, v.n) &*&
    <T>.own(currentThread, v.value) &*& <T>.own(currentThread, v.replacement);
@*/
//@ ens thread_token(currentThread) &*& *input |-> Option::None;
//@ on_unwind_ens thread_token(currentThread) &*& *input |-> Option::None;
{
    {
        //@ let_lft 'r = func_lft;
        // SAFETY: the input holds those same parts and both values.
        // This call's lifetime is contained in the allocator lifetime.
        unsafe { launch/*@::<'r, T, A>@*/(input.take().unwrap()) };
    }
}
