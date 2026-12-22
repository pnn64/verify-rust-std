#![unstable(feature = "raw_vec_internals", reason = "unstable const warnings", issue = "none")]
#![cfg_attr(test, allow(dead_code))]

// Adapted from the VeriFast 26.10 RawVec proof (see LICENSE-VeriFast).
//@ use std::num::niche_types::UsizeNoHighBit;
//@ use std::ptr::NonNull;
//@ use std::alloc::{Layout, alloc_id_t, Allocator, alloc_block_in};

// Note: This module is also included in the alloctests crate using #[path] to
// run the tests. See the comment there for an explanation why this is the case.

use core::marker::{Destruct, PhantomData};
use core::mem::{Alignment, ManuallyDrop, MaybeUninit, SizedTypeProperties};
use core::panic::UnwindSafe;
use core::ptr::{self, NonNull};
use core::{cmp, hint};

#[cfg(not(no_global_oom_handling))]
use crate::alloc::handle_alloc_error;
use crate::alloc::{Allocator, Global, Layout};
use crate::boxed::Box;
use crate::collections::TryReserveError;
use crate::collections::TryReserveErrorKind::*;

#[cfg(test)]
mod tests;

// One central function responsible for reporting capacity overflows. This'll
// ensure that the code generation related to these panics is minimal as there's
// only one location which panics rather than a bunch throughout the module.
#[cfg(not(no_global_oom_handling))]
#[cfg_attr(not(panic = "immediate-abort"), inline(never))]
const fn capacity_overflow() -> ! {
    panic!("capacity overflow");
}

enum AllocInit {
    /// The contents of the new memory are uninitialized.
    Uninitialized,
    #[cfg(not(no_global_oom_handling))]
    /// The new memory is guaranteed to be zeroed.
    Zeroed,
}

type Cap = core::num::niche_types::UsizeNoHighBit;

//@ fix Cap::new(n: usize) -> UsizeNoHighBit { UsizeNoHighBit::new(n) }

// SAFETY: 0 *definitely* is less than isize::MAX.
const ZERO_CAP: Cap = unsafe { Cap::new_unchecked(0) };

/// `Cap(cap)`, except if `T` is a ZST then `Cap::ZERO`.
///
/// # Safety: cap must be <= `isize::MAX`.
const unsafe fn new_cap<T>(cap: usize) -> Cap
//@ req std::mem::size_of::<T>() == 0 || cap <= isize::MAX;
//@ ens result == if std::mem::size_of::<T>() == 0 { Cap::new(0) } else { Cap::new(cap) };
//@ on_unwind_ens false;
{
    // SAFETY: Upheld by caller.
    if T::IS_ZST { ZERO_CAP } else { unsafe { Cap::new_unchecked(cap) } }
}

/// A low-level utility for more ergonomically allocating, reallocating, and deallocating
/// a buffer of memory on the heap without having to worry about all the corner cases
/// involved. This type is excellent for building your own data structures like Vec and VecDeque.
/// In particular:
///
/// * Produces `NonNull::dangling()` on zero-sized types.
/// * Produces `NonNull::dangling()` on zero-length allocations.
/// * Avoids freeing `NonNull::dangling()`.
/// * Catches all overflows in capacity computations (promotes them to "capacity overflow" panics).
/// * Guards against 32-bit systems allocating more than `isize::MAX` bytes.
/// * Provides niches for capacities greater than `isize::MAX`.
/// * Guards against overflowing your length.
/// * Calls `handle_alloc_error` for fallible allocations.
/// * Implements `Send`, `Sync` and `UnwindSafe` iff `(T, A)` does.
/// * Carries `PhantomData<T>` for auto trait and `may_dangle` correctness.
/// * Uses the excess returned from the allocator to use the largest available capacity.
///
/// This type does not in anyway inspect the memory that it manages. When dropped it *will*
/// free its memory, but it *won't* try to drop its contents. It is up to the user of `RawVec`
/// to handle the actual things *stored* inside of a `RawVec`.
///
/// Note that the excess of a zero-sized types is always infinite, so `capacity()` always returns
/// `usize::MAX`. This means that you need to be careful when round-tripping this type with a
/// `Box<[T]>`, since `capacity()` won't yield the length.
#[allow(missing_debug_implementations)]
pub(crate) struct RawVec<T, A: Allocator = Global> {
    inner: RawVecInner<A>,
    _marker: PhantomData<T>,
}

/// Like a `RawVec`, but only generic over the allocator, not the type.
///
/// As such, all the methods need the layout passed-in as a parameter.
///
/// Having this separation reduces the amount of code we need to monomorphize,
/// as most operations don't need the actual type, just its layout.
#[allow(missing_debug_implementations)]
struct RawVecInner<A: Allocator = Global> {
    ptr: NonNull<u8>,
    /// Never used for ZSTs; it's `capacity()`'s responsibility to return usize::MAX in that case.
    ///
    /// # Safety
    ///
    /// `cap` must be in the `0..=isize::MAX` range.
    cap: Cap,
    alloc: A,
}

// FIXME: Consider moving these impls to `RawVec`, once #162850 is resolved.
unsafe impl<A: Allocator + Send> Send for RawVecInner<A> {}
unsafe impl<A: Allocator + Sync> Sync for RawVecInner<A> {}
impl<A: Allocator + UnwindSafe> UnwindSafe for RawVecInner<A> {}

/*@

lem mul_zero(x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens (x * y == 0) == (x == 0 || y == 0);
{
    if x == 0 {
        if y == 0 {
        } else {
        }
    } else {
        if y == 0 {
        } else {
            mul_mono_l(1, y, x);
        }
    }
}

fix logical_capacity(cap: UsizeNoHighBit, elem_size: usize) -> usize {
    if elem_size == 0 { usize::MAX } else { cap.as_inner() }
}

pred RawVecInner<A>(t: thread_id_t, self: RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    Allocator(t, self.alloc, alloc_id) &*&
    capacity == logical_capacity(self.cap, elemLayout.size()) &*&
    ptr == self.ptr.as_ptr() &*&
    ptr as usize % elemLayout.align() == 0 &*&
    pointer_within_limits(ptr) == true &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
    if capacity * elemLayout.size() == 0 {
        true
    } else {
        alloc_block_in(alloc_id, ptr, allocLayout)
    };

lem RawVecInner_send_<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& RawVecInner::<A>(?t0, ?self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& RawVecInner::<A>(t1, self_, elemLayout, alloc_id, ptr, capacity);
{
    open RawVecInner(t0, self_, elemLayout, alloc_id, ptr, capacity);
    std::alloc::Allocator_send(t1, self_.alloc);
    close RawVecInner(t1, self_, elemLayout, alloc_id, ptr, capacity);
}

pred<A> <RawVecInner<A>>.own(t, self_) = <A>.own(t, self_.alloc);

lem RawVecInner_drop<A>()
    req RawVecInner_own::<A>(?_t, ?_v);
    ens std::num::niche_types::UsizeNoHighBit_own(_t, _v.cap) &*& <A>.own(_t, _v.alloc);
{
    open RawVecInner_own::<A>(_t, _v);
    std::num::niche_types::close_UsizeNoHighBit_own(_t, _v.cap);
}

lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    open RawVecInner_own::<A0>(t, v);
    own_mono::<A0, A1>(t, v.alloc);
    close RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
}

lem RawVecInner_send<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& RawVecInner_own::<A>(?t0, ?v);
    ens type_interp::<A>() &*& RawVecInner_own::<A>(t1, v);
{
    open RawVecInner_own::<A>(t0, v);
    Send::send::<A>(t0, t1, v.alloc);
    close RawVecInner_own::<A>(t1, v);
}

lem_auto RawVecInner_inv<A: ?Sized>()
    req RawVecInner::<A>(?t, ?self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens RawVecInner::<A>(t, self_, elemLayout, alloc_id, ptr, capacity) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % elemLayout.align() == 0 &*&
        elemLayout.repeat(capacity) != none &*&
        0 <= capacity &*& capacity <= usize::MAX;
{
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    std::alloc::Allocator_inv();
    std::alloc::Layout_inv(elemLayout);
    close RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
}

lem RawVecInner_inv2<A>()
    req RawVecInner::<A>(?t, ?self_, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens RawVecInner::<A>(t, self_, elemLayout, alloc_id, ptr, capacity) &*&
        pointer_within_limits(ptr) == true &*& ptr as usize % elemLayout.align() == 0 &*&
        0 <= capacity &*& capacity <= usize::MAX &*&
        if elemLayout.size() == 0 { capacity == usize::MAX } else { capacity <= isize::MAX };
{
    open RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    close RawVecInner(t, self_, elemLayout, alloc_id, ptr, capacity);
}

pred RawVec<T, A>(t: thread_id_t, self: RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =
    RawVecInner(t, self.inner, Layout::new::<T>, alloc_id, ?ptr_, capacity) &*& ptr == ptr_ as *T;

pred<T, A> <RawVec<T, A>>.own(t, self_) = RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);

lem RawVec_send_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& RawVec::<T, A>(?t0, ?v, ?alloc_id, ?ptr, ?capacity);
    ens type_interp::<A>() &*& RawVec::<T, A>(t1, v, alloc_id, ptr, capacity);
{
    open RawVec(t0, v, alloc_id, ptr, capacity);
    RawVecInner_send_::<A>(t1);
    close RawVec(t1, v, alloc_id, ptr, capacity);
}

lem RawVec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(RawVec<T, A>)) == true &*& RawVec_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& RawVec_own::<T, A>(t1, v);
{
    open <RawVec<T, A>>.own(t0, v);
    RawVec_send_(t1);
    close <RawVec<T, A>>.own(t1, v);
}

lem RawVec_inv<T, A>()
    req RawVec::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?capacity);
    ens RawVec::<T, A>(t, self_, alloc_id, ptr, capacity) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= capacity &*& capacity <= usize::MAX;
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    RawVecInner_inv();
    close RawVec(t, self_, alloc_id, ptr, capacity);
}

lem RawVec_inv2<T, A>()
    req RawVec::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?capacity);
    ens RawVec::<T, A>(t, self_, alloc_id, ptr, capacity) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= capacity &*&
        Layout::new::<T>().repeat(capacity) != none &*&
        if std::mem::size_of::<T>() == 0 { capacity == usize::MAX } else { capacity <= isize::MAX };
{
    open RawVec(t, self_, alloc_id, ptr, capacity);
    RawVecInner_inv2();
    close RawVec(t, self_, alloc_id, ptr, capacity);
}


// Adapted from init_ref_readonly_points_to_shared for the Nlft mask.
lem init_header_ref<H>(p: *H)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]points_to_shared(?k, x, ?v) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [_]points_to_shared(k, p, v) &*& [_]frac_borrow(k, ref_initialized_(p)) &*& [q]lifetime_token(k);
{
    open points_to_shared(k, x, v);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, v), q);
    open [?f]mk_points_to::<H>(x, v)();
    init_ref_readonly(p, 1/2);
    close [f/2]mk_points_to::<H>(p, v)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, f/2) &*& [f/2](*x |-> v);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<H>(Ctx, f, mk_points_to(p, v), p, mk_points_to(x, v))() {
            open Ctx();
            open [f/2]mk_points_to::<H>(p, v)();
            end_ref_readonly(p);
            close [f]mk_points_to::<H>(x, v)();
        } {
            close_frac_borrow_for_init_ref_lemma::<H>();
        }
    }
    close points_to_shared(k, p, v);
    leak points_to_shared(k, p, v);
}

pred<A> <RawVecInner<A>>.share(k, t, l) =
    [_]points_to_shared(k, l, ?v);

lem RawVecInner_share_full<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, RawVecInner_full_borrow_content::<A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]RawVecInner_share::<A>(k, t, l) &*& [q]lifetime_token(k);
{
    let k1 = open_full_borrow_strong_m(k, RawVecInner_full_borrow_content::<A>(t, l), q);
    open RawVecInner_full_borrow_content::<A>(t, l)();
    let v = *l;
    close_points_to(l);
    close mk_points_to::<RawVecInner<A>>(l, v)();
    {
        pred Rest() = <RawVecInner<A>>.own(t, v);
        close Rest();
        produce_lem_ptr_chunk full_borrow_convert_strong(Rest, mk_points_to(l, v), k1, RawVecInner_full_borrow_content::<A>(t, l))() {
            open Rest();
            open mk_points_to::<RawVecInner<A>>(l, v)();
            open_points_to(l);
            close RawVecInner_full_borrow_content::<A>(t, l)();
        } {
            close_full_borrow_strong_m(k1, RawVecInner_full_borrow_content::<A>(t, l), mk_points_to(l, v));
        }
    }
    full_borrow_mono(k1, k, mk_points_to(l, v));
    full_borrow_into_frac_m(k, mk_points_to(l, v));
    close points_to_shared(k, l, v);
    leak points_to_shared(k, l, v);
    close RawVecInner_share::<A>(k, t, l);
    leak RawVecInner_share::<A>(k, t, l);
}

lem RawVecInner_share_mono<A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVecInner_share::<A>(k, t, l);
    ens type_interp::<A>() &*& [_]RawVecInner_share::<A>(k1, t, l);
{
    open RawVecInner_share::<A>(k, t, l);
    open points_to_shared(k, l, ?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close points_to_shared(k1, l, v);
    leak points_to_shared(k1, l, v);
    close RawVecInner_share::<A>(k1, t, l);
    leak RawVecInner_share::<A>(k1, t, l);
}

lem init_ref_RawVecInner<A>(p: *RawVecInner<A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_]RawVecInner_share::<A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]RawVecInner_share::<A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open RawVecInner_share::<A>(k, t, x);
    raw_vec::init_header_ref(p);
    close RawVecInner_share::<A>(k, t, p);
    leak RawVecInner_share::<A>(k, t, p);
}

pred<T, A> <RawVec<T, A>>.share(k, t, l) =
    [_]points_to_shared(k, l, ?v);

lem RawVec_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, RawVec_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]RawVec_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let k1 = open_full_borrow_strong_m(k, RawVec_full_borrow_content::<T, A>(t, l), q);
    open RawVec_full_borrow_content::<T, A>(t, l)();
    let v = *l;
    close_points_to(l);
    close mk_points_to::<RawVec<T, A>>(l, v)();
    {
        pred Rest() = <RawVec<T, A>>.own(t, v);
        close Rest();
        produce_lem_ptr_chunk full_borrow_convert_strong(Rest, mk_points_to(l, v), k1, RawVec_full_borrow_content::<T, A>(t, l))() {
            open Rest();
            open mk_points_to::<RawVec<T, A>>(l, v)();
            open_points_to(l);
            close RawVec_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m(k1, RawVec_full_borrow_content::<T, A>(t, l), mk_points_to(l, v));
        }
    }
    full_borrow_mono(k1, k, mk_points_to(l, v));
    full_borrow_into_frac_m(k, mk_points_to(l, v));
    close points_to_shared(k, l, v);
    leak points_to_shared(k, l, v);
    close RawVec_share::<T, A>(k, t, l);
    leak RawVec_share::<T, A>(k, t, l);
}

lem RawVec_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVec_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]RawVec_share::<T, A>(k1, t, l);
{
    open RawVec_share::<T, A>(k, t, l);
    open points_to_shared(k, l, ?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close points_to_shared(k1, l, v);
    leak points_to_shared(k1, l, v);
    close RawVec_share::<T, A>(k1, t, l);
    leak RawVec_share::<T, A>(k1, t, l);
}

lem init_ref_RawVec<T, A>(p: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_]RawVec_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]RawVec_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open RawVec_share::<T, A>(k, t, x);
    raw_vec::init_header_ref(p);
    close RawVec_share::<T, A>(k, t, p);
    leak RawVec_share::<T, A>(k, t, p);
}

@*/

/*@
// Growth helpers for the ported grow_one, adapted from the release's Vec
// example. They share a RawVecInner for the duration of an allocator call.
// Only the abort-mode proof keeps them (see PORTED_GHOST in check.py).

pred_ctor RawVecInner_frac_borrow_content<A>(l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize)(;) =
    struct_RawVecInner_padding(l) &*&
    (*l).ptr |-> ?u &*&
    (*l).cap |-> ?cap &*&
    capacity == logical_capacity(cap, elemLayout.size()) &*&
    ptr == u.as_ptr() &*&
    ptr as usize % elemLayout.align() == 0 &*&
    pointer_within_limits(ptr) == true &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));

pred RawVecInner_share_<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    pointer_within_limits(&(*l).alloc) == true &*&
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, alloc_id) &*&
    elemLayout.repeat(capacity) != none &*& capacity <= usize::MAX &*&
    [_]frac_borrow(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)) &*& ptr != 0;

lem RawVecInner_share__inv<A>()
    req [_]RawVecInner_share_::<A>(?k, ?t, ?l, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens ptr != 0 &*& elemLayout.repeat(capacity) != none &*& capacity <= usize::MAX;
{
    open RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}


pred RawVecInner_share0_end_token<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =
    borrow_end_token(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id)) &*&
    borrow_end_token(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)) &*&
    elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));

lem share_RawVecInner0<A>(k: lifetime_t, l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        *l |-> ?self_ &*&
        Allocator(?t, self_.alloc, ?alloc_id) &*&
        capacity == logical_capacity(self_.cap, elemLayout.size()) &*&
        ptr == self_.ptr.as_ptr() &*&
        ptr as usize % elemLayout.align() == 0 &*&
        pointer_within_limits(ptr) == true &*&
        elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity) &*&
        RawVecInner_share0_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
{
    close RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    borrow(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    full_borrow_into_frac(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    points_to_limits(&(*l).alloc);
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    borrow(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
    std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, alloc_id);
    std::num::niche_types::UsizeNoHighBit_inv(self_.cap);
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    close RawVecInner_share0_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

lem end_share_RawVecInner0<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req RawVecInner_share0_end_token(?k, ?t, l, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*&
        Allocator(t, self_.alloc, alloc_id) &*&
        capacity == logical_capacity(self_.cap, elemLayout.size()) &*&
        ptr == self_.ptr.as_ptr() &*&
        ptr as usize % elemLayout.align() == 0 &*&
        pointer_within_limits(ptr) == true &*&
        elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));
{
    open RawVecInner_share0_end_token(k, t, l, elemLayout, alloc_id, ptr, capacity);
    borrow_end(k, std::alloc::Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id));
    std::alloc::open_Allocator_full_borrow_content_(t, &(*l).alloc, alloc_id);
    borrow_end(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
}

lem init_ref_RawVecInner_<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*&
        [_]RawVecInner_share_(?k, ?t, l0, ?elemLayout, ?alloc_id, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity) &*&
        [_]frac_borrow(k, ref_initialized_(l));
{
    open_ref_init_perm_RawVecInner(l);
    open RawVecInner_share_(k, t, l0, elemLayout, alloc_id, ptr, capacity);
    std::alloc::init_ref_Allocator_share(k, t, &(*l).alloc);
    frac_borrow_sep(k, RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc));
    open_frac_borrow_strong_(
        k,
        sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)),
        q);
    open [?f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
    open [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
    open [f]ref_initialized_::<A>(&(*l).alloc)();
    let ptr_ = (*l0).ptr;
    let cap_ = (*l0).cap;
    init_ref_readonly(&(*l).ptr, 1/2);
    init_ref_readonly(&(*l).cap, 1/2);
    init_ref_padding_RawVecInner(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        close_ref_initialized_RawVecInner(l);
        open P();
    }
    close [f/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    close scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
    close [f]ref_initialized_::<RawVecInner<A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l)))();
    
    {
        pred Ctx() =
            ref_padding_end_token(l, l0, f/2) &*& [f/2]struct_RawVecInner_padding(l0) &*& [1 - f]ref_padding_initialized(l) &*&
            ref_readonly_end_token(&(*l).ptr, &(*l0).ptr, f/2) &*& [f/2](*l0).ptr |-> ptr_ &*& [1 - f]ref_initialized(&(*l).ptr) &*&
            ref_readonly_end_token(&(*l).cap, &(*l0).cap, f/2) &*& [f/2](*l0).cap |-> cap_ &*& [1 - f]ref_initialized(&(*l).cap);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
                Ctx,
                sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l))),
                f,
                sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc)))() {
            open sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l)))();
            open scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
            open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
            open scaledp(f, ref_initialized_(l))();
            open ref_initialized_::<RawVecInner<A>>(l)();
            open Ctx();
            open_ref_initialized_RawVecInner(l);
            end_ref_readonly(&(*l).ptr);
            end_ref_readonly(&(*l).cap);
            end_ref_padding_RawVecInner(l);
            close [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
            close [f]ref_initialized_::<A>(&(*l).alloc)();
            close [f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), ref_initialized_(&(*l).alloc))();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l))));
    frac_borrow_split(k, scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), scaledp(f, ref_initialized_(l)));
    frac_borrow_implies_scaled(k, f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    assert pointer_within_limits(ref_origin(&(*l0).alloc)) == true;
    close RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    leak RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
}

@*/

/*@
// Allocator::grow axiom. On success the pinned std specification of
// Allocator::grow returns the new block with unknown contents, unlike its
// specification of shrink. The Allocator documentation and the default grow,
// which copies old_layout.size() bytes, keep the old contents. finish_grow
// applies this lemma once, right after its grow call succeeds.
lem Allocator_grow_keeps_contents(p: *u8, bs: list<option<u8>>)
    req array_at_lft_(?k, p, ?n, _) &*& length(bs) <= n;
    ens array_at_lft_(k, p, n, ?bs1) &*& take(length(bs), bs1) == bs;
{
    assume(false);
}
@*/

impl<T> RawVec<T, Global> {
    /// Creates the biggest possible `RawVec` (on the system heap)
    /// without allocating. If `T` has positive size, then this makes a
    /// `RawVec` with capacity `0`. If `T` is zero-sized, then it makes a
    /// `RawVec` with capacity `usize::MAX`. Useful for implementing
    /// delayed allocation.
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self::new_in(Global)
    }

    /// Creates a `RawVec` (on the system heap) with exactly the
    /// capacity and alignment requirements for a `[T; capacity]`. This is
    /// equivalent to calling `RawVec::new` when `capacity` is `0` or `T` is
    /// zero-sized. Note that if `T` is zero-sized this means you will
    /// *not* get a `RawVec` with the requested capacity.
    ///
    /// Non-fallible version of `try_with_capacity`
    ///
    /// # Panics
    ///
    /// Panics if the requested capacity exceeds `isize::MAX` bytes.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(any(no_global_oom_handling, test)))]
    #[must_use]
    #[inline]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self { inner: RawVecInner::with_capacity(capacity, T::LAYOUT), _marker: PhantomData }
    }

    /// Like `with_capacity`, but guarantees the buffer is zeroed.
    #[cfg(not(any(no_global_oom_handling, test)))]
    #[must_use]
    #[inline]
    pub(crate) fn with_capacity_zeroed(capacity: usize) -> Self {
        Self {
            inner: RawVecInner::with_capacity_zeroed_in(capacity, Global, T::LAYOUT),
            _marker: PhantomData,
        }
    }
}

impl RawVecInner<Global> {
    #[cfg(not(any(no_global_oom_handling, test)))]
    #[must_use]
    #[inline]
    fn with_capacity(capacity: usize, elem_layout: Layout) -> Self {
        match Self::try_allocate_in(capacity, AllocInit::Uninitialized, Global, elem_layout) {
            Ok(res) => res,
            Err(err) => handle_error(err),
        }
    }
}

// Tiny Vecs are dumb. Skip to:
// - 8 if the element size is 1, because any heap allocator is likely
//   to round up a request of less than 8 bytes to at least 8 bytes.
// - 4 if elements are moderate-sized (<= 1 KiB).
// - 1 otherwise, to avoid wasting too much space for very short Vecs.
const fn min_non_zero_cap(size: usize) -> usize
//@ req true;
//@ ens 1 <= result;
{
    if size == 1 {
        8
    } else if size <= 1024 {
        4
    } else {
        1
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
#[rustfmt::skip] // FIXME(fee1-dead): temporary measure before rustfmt is bumped
const impl<T, A: [const] Allocator + [const] Destruct> RawVec<T, A> {
    /// Like `with_capacity`, but parameterized over the choice of
    /// allocator for the returned `RawVec`.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        Self {
            inner: RawVecInner::with_capacity_in(capacity, alloc, T::LAYOUT),
            _marker: PhantomData,
        }
    }

    /// A specialized version of `self.reserve(len, 1)` which requires the
    /// caller to ensure `len == self.capacity()`.
    #[cfg(not(no_global_oom_handling))]
    #[inline(never)]
    pub(crate) fn grow_one(&mut self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*& RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        take(capacity0, vs1) == vs &*& capacity0 < capacity1;
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, ?self0);
        call();
        close <RawVec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ size_align::<T>();
        //@ std::alloc::Layout_inv(Layout::new::<T>());
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ open_points_to(self);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.grow_one(T::LAYOUT); }
        //@ close_points_to(self);
        //@ assert RawVecInner(t, ?inner1, _, alloc_id, ?ptr1, ?capacity1);
        //@ assert array_at_lft_(alloc_id.lft, ptr1, capacity1 * std::mem::size_of::<T>(), ?bs1);
        //@ close RawVec(t, *self, alloc_id, ptr1 as *T, capacity1);
        //@ u8s_at_lft__to_array_at_lft_(ptr1 as *T, capacity1);
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
    }
}

impl<T, A: Allocator> RawVec<T, A> {
    #[cfg(not(no_global_oom_handling))]
    pub(crate) const MIN_NON_ZERO_CAP: usize = min_non_zero_cap(size_of::<T>());

    /// Like `new`, but parameterized over the choice of allocator for
    /// the returned `RawVec`.
    #[inline]
    pub(crate) const fn new_in(alloc: A) -> Self {
        // Check assumption made in `current_memory`
        const { assert!(T::LAYOUT.size() % T::LAYOUT.align() == 0) };
        Self { inner: RawVecInner::new_in(alloc, Alignment::of::<T>()), _marker: PhantomData }
    }

    /// Like `try_with_capacity`, but parameterized over the choice of
    /// allocator for the returned `RawVec`.
    #[inline]
    pub(crate) fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<Self, TryReserveError> {
        match RawVecInner::try_with_capacity_in(capacity, alloc, T::LAYOUT) {
            Ok(inner) => Ok(Self { inner, _marker: PhantomData }),
            Err(e) => Err(e),
        }
    }

    /// Like `with_capacity_zeroed`, but parameterized over the choice
    /// of allocator for the returned `RawVec`.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn with_capacity_zeroed_in(capacity: usize, alloc: A) -> Self {
        Self {
            inner: RawVecInner::with_capacity_zeroed_in(capacity, alloc, T::LAYOUT),
            _marker: PhantomData,
        }
    }

    /// Converts the entire buffer into `Box<[MaybeUninit<T>]>` with the specified `len`.
    ///
    /// Note that this will correctly reconstitute any `cap` changes
    /// that may have been performed. (See description of type for details.)
    ///
    /// # Safety
    ///
    /// * `len` must be greater than or equal to the most recently requested capacity, and
    /// * `len` must be less than or equal to `self.capacity()`.
    ///
    /// Note, that the requested capacity and `self.capacity()` could differ, as
    /// an allocator could overallocate and return a greater memory block than requested.
    pub(crate) unsafe fn into_box(self, len: usize) -> Box<[MaybeUninit<T>], A> {
        // Sanity-check one half of the safety requirement (we cannot check the other half).
        debug_assert!(
            len <= self.capacity(),
            "`len` must be smaller than or equal to `self.capacity()`"
        );

        let me = ManuallyDrop::new(self);
        let slice = me.ptr().cast::<MaybeUninit<T>>().cast_slice(len);
        // SAFETY: `slice` is a valid pointer for `len` `T`s, and the
        // above `ManuallyDrop` ensures that the destructor of `me` which
        // would free the allocation is never run. The caller upholds that
        // `len` meets or exceeds the last requested capacity, ensuring that
        // the layout generated when dropping the resulting `Box` fits the
        // allocation the `RawVec` created.
        //
        // Moving the allocator out of `me.inner` is also sound since it is
        // never accessed after this point.
        unsafe { Box::from_raw_in(slice, ptr::read(&me.inner.alloc)) }
    }

    /// Reconstitutes a `RawVec` from a pointer, capacity, and allocator.
    ///
    /// # Safety
    ///
    /// The `ptr` must be allocated (via the given allocator `alloc`), and with the given
    /// `capacity`.
    /// The `capacity` cannot exceed `isize::MAX` for sized types. (only a concern on 32-bit
    /// systems). For ZSTs capacity is ignored.
    /// If the `ptr` and `capacity` come from a `RawVec` created via `alloc`, then this is
    /// guaranteed.
    #[inline]
    pub(crate) const unsafe fn from_raw_parts_in(ptr: *mut T, capacity: usize, alloc: A) -> Self
    /*@
    req Allocator(?t, alloc, ?alloc_id) &*&
        ptr as usize != 0 &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr as *u8, allocLayout)
        };
    @*/
    //@ ens RawVec(t, result, alloc_id, ptr, ?capacity_) &*& capacity <= capacity_;
    {
        // SAFETY: Precondition passed to the caller
        unsafe {
            let ptr = ptr.cast();
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            /*@
            if 1 <= std::mem::size_of::<T>() {
                if capacity != 0 {
                    mul_zero(capacity, std::mem::size_of::<T>());
                    assert Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride));
                    std::alloc::Layout_repeat_some(Layout::new::<T>(), capacity);
                    div_rem_nonneg(isize::MAX, std::mem::align_of::<T>());
                    mul_mono_l(1, std::mem::size_of::<T>(), capacity);
                    mul_mono_l(std::mem::size_of::<T>(), stride, capacity);
                    std::alloc::Layout_inv(allocLayout);
                }
            }
            @*/
            let capacity = new_cap::<T>(capacity);
            //@ close exists(Layout::new::<T>());
            let r = Self {
                inner: RawVecInner::from_raw_parts_in(ptr, capacity, alloc),
                _marker: PhantomData,
            };
            //@ close RawVec(t, r, alloc_id, ptr, _);
            r
        }
    }

    /// A convenience method for hoisting the non-null precondition out of [`RawVec::from_raw_parts_in`].
    ///
    /// # Safety
    ///
    /// See [`RawVec::from_raw_parts_in`].
    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub(crate) const unsafe fn from_nonnull_in(ptr: NonNull<T>, capacity: usize, alloc: A) -> Self
    /*@
    req Allocator(?t, alloc, ?alloc_id) &*&
        ptr.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(ptr.as_ptr()) == true &*&
        if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr.as_ptr() as *u8, allocLayout)
        };
    @*/
    //@ ens RawVec(t, result, alloc_id, ptr.as_ptr(), ?capacity_) &*& capacity <= capacity_;
    {
        // SAFETY: Precondition passed to the caller
        unsafe {
            let ptr = ptr.cast();
            //@ std::ptr::NonNull_Sized_as_ptr(ptr);
            //@ std::alloc::Layout_inv(Layout::new::<T>());
            /*@
            if 1 <= std::mem::size_of::<T>() && capacity != 0 {
                mul_zero(capacity, std::mem::size_of::<T>());
                assert Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride));
                std::alloc::Layout_repeat_some(Layout::new::<T>(), capacity);
                std::alloc::Layout_inv(allocLayout);
                div_rem_nonneg(isize::MAX, std::mem::align_of::<T>());
                mul_mono_l(1, std::mem::size_of::<T>(), capacity);
                mul_mono_l(std::mem::size_of::<T>(), stride, capacity);
            }
            @*/
            let capacity = new_cap::<T>(capacity);
            //@ close exists(Layout::new::<T>());
            let r = Self { inner: RawVecInner::from_nonnull_in(ptr, capacity, alloc), _marker: PhantomData };
            //@ close RawVec(t, r, alloc_id, _, _);
            r
        }
    }

    /// Gets a raw pointer to the start of the allocation. Note that this is
    /// `NonNull::dangling()` if `capacity == 0` or `T` is zero-sized. In the former case, you must
    /// be careful.
    #[inline]
    pub(crate) const fn ptr(&self) -> *mut T
    //@ req [?f](*self |-> ?v);
    //@ ens [f](*self |-> v) &*& result == v.inner.ptr.as_ptr() as *T;
    /*@
    on_unwind_ens
        [f]struct_RawVec_padding(self) &*&
        ref_readonly_end_token(?raw_r, (&(*self).inner), f/2) &*& ref_initialized(raw_r) &*&
        [f/2](*(&(*self).inner) |-> v.inner) &*&
        ref_readonly_end_token(?inner_r, raw_r, f/4) &*& ref_initialized(inner_r) &*&
        [f/4](*raw_r |-> v.inner) &*& [f/4](*inner_r |-> v.inner);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        open points_to_shared(k, self, ?x);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, mk_points_to(self, x), q);
        open [?g]mk_points_to::<RawVec<T, A>>(self, x)();
        let outcome = call();
        match outcome {
            returning(r) => {}
            unwinding => {
                assert ref_readonly_end_token(?raw_r, &(*self).inner, _);
                assert ref_readonly_end_token(?inner_r, raw_r, _);
                end_ref_readonly(inner_r);
                end_ref_readonly(raw_r);
                open_points_to(&(*self).inner);
                close_points_to(self, g);
            }
        }
        close [g]mk_points_to::<RawVec<T, A>>(self, x)();
        close_frac_borrow(g, mk_points_to(self, x));
    }
    @*/
    {
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner, f);
        //@ let p = precreate_ref(&(*self).inner);
        //@ init_ref_readonly(p, 1/2);
        let r = self.inner.ptr();
        //@ end_ref_readonly(p);
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self, f);
        r
    }

    #[inline]
    pub(crate) const fn non_null(&self) -> NonNull<T> {
        self.inner.non_null()
    }

    /// Gets the capacity of the allocation.
    ///
    /// This will always be `usize::MAX` if `T` is zero-sized.
    #[inline]
    pub(crate) const fn capacity(&self) -> usize
    //@ req [?f](*self |-> ?v);
    //@ ens [f](*self |-> v) &*& result == logical_capacity(v.inner.cap, std::mem::size_of::<T>());
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        open points_to_shared(k, self, ?x);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, mk_points_to(self, x), q);
        open [?g]mk_points_to::<RawVec<T, A>>(self, x)();
        let result = call();
        close [g]mk_points_to::<RawVec<T, A>>(self, x)();
        close_frac_borrow(g, mk_points_to(self, x));
    }
    @*/
    {
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner, f);
        //@ let p = precreate_ref(&(*self).inner);
        //@ init_ref_readonly(p, 1/2);
        let r = self.inner.capacity(size_of::<T>());
        //@ end_ref_readonly(p);
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self, f);
        r
    }

    /// Returns a shared reference to the allocator backing this `RawVec`.
    #[inline]
    pub(crate) const fn allocator(&self) -> &A {
        self.inner.allocator()
    }

    /// Ensures that the buffer contains at least enough space to hold `len +
    /// additional` elements. If it doesn't already have enough capacity, will
    /// reallocate enough space plus comfortable slack space to get amortized
    /// *O*(1) behavior. Will limit this behavior if it would needlessly cause
    /// itself to panic.
    ///
    /// If `len` exceeds `self.capacity()`, this may fail to actually allocate
    /// the requested space. This is not really unsafe, but the unsafe
    /// code *you* write that relies on the behavior of this function may break.
    ///
    /// This is ideal for implementing a bulk-push operation like `extend`.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn reserve(&mut self, len: usize, additional: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve(len, additional, T::LAYOUT) }
    }

    /// The same as `reserve`, but returns on errors instead of panicking or aborting.
    pub(crate) fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError> {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.try_reserve(len, additional, T::LAYOUT) }
    }

    /// Ensures that the buffer contains at least enough space to hold `len +
    /// additional` elements. If it doesn't already, will reallocate the
    /// minimum possible amount of memory necessary. Generally this will be
    /// exactly the amount of memory necessary, but in principle the allocator
    /// is free to give back more than we asked for.
    ///
    /// If `len` exceeds `self.capacity()`, this may fail to actually allocate
    /// the requested space. This is not really unsafe, but the unsafe code
    /// *you* write that relies on the behavior of this function may break.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(no_global_oom_handling))]
    pub(crate) fn reserve_exact(&mut self, len: usize, additional: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve_exact(len, additional, T::LAYOUT) }
    }

    /// The same as `reserve_exact`, but returns on errors instead of panicking or aborting.
    pub(crate) fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError> {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.try_reserve_exact(len, additional, T::LAYOUT) }
    }

    /// Shrinks the buffer down to the specified capacity. If the given amount
    /// is 0, actually completely deallocates.
    ///
    /// # Panics
    ///
    /// Panics if the given amount is *larger* than the current capacity.
    ///
    /// # Aborts
    ///
    /// Aborts on OOM.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn shrink_to_fit(&mut self, cap: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.shrink_to_fit(cap, T::LAYOUT) }
    }

    /// Shrinks the buffer down to the specified capacity. If the given amount
    /// is 0, actually completely deallocates.
    ///
    /// # Errors
    ///
    /// This function returns an error if the allocator cannot shrink the allocation.
    ///
    /// # Panics
    ///
    /// Panics if the given amount is *larger* than the current capacity.
    #[inline]
    pub(crate) fn try_shrink_to_fit(&mut self, cap: usize) -> Result<(), TryReserveError> {
        // SAFETY: Layout is valid for T.
        unsafe { self.inner.try_shrink_to_fit(cap, T::LAYOUT) }
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const unsafe impl<#[may_dangle] T, A: [const] Allocator + [const] Destruct> Drop for RawVec<T, A> {
    /// Frees the memory owned by the `RawVec` *without* trying to drop its contents.
    fn drop(&mut self) {
        // SAFETY: We are in a Drop impl, self.inner will not be used again.
        unsafe { self.inner.deallocate(T::LAYOUT) }
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
#[rustfmt::skip] // FIXME(fee1-dead): temporary measure before rustfmt is bumped
const impl<A: [const] Allocator + [const] Destruct> RawVecInner<A> {
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    fn with_capacity_in(capacity: usize, alloc: A, elem_layout: Layout) -> Self {
        match Self::try_allocate_in(capacity, AllocInit::Uninitialized, alloc, elem_layout) {
            Ok(this) => {
                // SAFETY: We already allocated at least `capacity`.
                unsafe {
                    // Make it more obvious that a subsequent Vec::reserve(capacity) will not allocate.
                    hint::assert_unchecked(!this.needs_to_grow(0, capacity, elem_layout));
                }
                this
            }
            Err(err) => handle_error(err),
        }
    }

    fn try_allocate_in(
        capacity: usize,
        init: AllocInit,
        alloc: A,
        elem_layout: Layout,
    ) -> Result<Self, TryReserveError> {
        // We avoid `unwrap_or_else` here because it bloats the amount of
        // LLVM IR generated.
        let layout = match layout_array(capacity, elem_layout) {
            Ok(layout) => layout,
            Err(_) => return Err(CapacityOverflow.into()),
        };

        // Don't allocate here because `Drop` will not deallocate when `capacity` is 0.
        if layout.size() == 0 {
            return Ok(Self::new_in(alloc, elem_layout.alignment()));
        }

        let result = match init {
            AllocInit::Uninitialized => alloc.allocate(layout),
            #[cfg(not(no_global_oom_handling))]
            AllocInit::Zeroed => alloc.allocate_zeroed(layout),
        };
        let ptr = match result {
            Ok(ptr) => ptr,
            Err(_) => return Err(AllocError { layout, non_exhaustive: () }.into()),
        };

        // Allocators currently return a `NonNull<[u8]>` whose length
        // matches the size requested. If that ever changes, the capacity
        // here should change to `ptr.len() / size_of::<T>()`.
        Ok(Self {
            ptr: ptr.cast(),
            // SAFETY: We return early if `T` is a ZST, and if `capacity` would
            // overflow an isize layout creation would have returned early as well.
            cap: unsafe { Cap::new_unchecked(capacity) },
            alloc,
        })
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn grow_one(&mut self, elem_layout: Layout)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs);
    @*/
    /*@
    ens thread_token(t) &*& *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
        take(capacity0 * elem_layout.size(), bs1) == bs &*& capacity0 < capacity1;
    @*/
    {
        //@ RawVecInner_inv2::<A>();
        //@ open RawVecInner(t, self0, elem_layout, alloc_id, ptr0, capacity0);
        //@ std::num::niche_types::UsizeNoHighBit_inv(self0.cap);
        //@ close RawVecInner(t, self0, elem_layout, alloc_id, ptr0, capacity0);
        //@ open_points_to(self);
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.grow_amortized(self.cap.as_inner(), 1, elem_layout) } {
            //@ assume(false); // Diverging error handler, see DIVERGING in check.py.
            handle_error(err); //~allow_dead_code
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - The sum of `len` and `additional` must be greater than the current capacity
    unsafe fn grow_amortized(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs) &*&
        (elem_layout.size() == 0 || capacity0 < len + additional);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs &*&
                1 <= elem_layout.size() &*& len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/
    {
        // This is ensured by the calling contexts.
        if cfg!(debug_assertions) { //~allow_dead_code // FIXME: The source location associated with a dead `else` branch is the entire `if` statement :-(
            assert!(additional > 0);
        }

        if elem_layout.size() == 0 {
            // Since we return a capacity of `usize::MAX` when `elem_size` is
            // 0, getting to here necessarily means the `RawVec` is overfull.
            //@ close <collections::TryReserveErrorKind>.own(t, collections::TryReserveErrorKind::CapacityOverflow);
            return Err(CapacityOverflow.into());
        }

        // Nothing we can really do about these checks, sadly.
        //@ close <collections::TryReserveErrorKind>.own(t, collections::TryReserveErrorKind::CapacityOverflow);
        let required_cap = len.checked_add(additional).ok_or(CapacityOverflow)?;
        //@ leak <collections::TryReserveErrorKind>.own(t, collections::TryReserveErrorKind::CapacityOverflow);

        //@ open_points_to(self);
        //@ std::num::niche_types::UsizeNoHighBit_inv(self0.cap);
        // This guarantees exponential growth. The doubling cannot overflow
        // because `cap <= isize::MAX` and the type of `cap` is `usize`.
        let cap0 = cmp::max(self.cap.as_inner() * 2, required_cap);
        let cap = cmp::max(min_non_zero_cap(elem_layout.size()), cap0);

        //@ let k = begin_lifetime();
        //@ open RawVecInner(t, self0, elem_layout, alloc_id, ptr0, capacity0);
        //@ share_RawVecInner0(k, self, elem_layout, ptr0, capacity0);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        let finish_grow_result;
        {
            //@ let_lft 'a = k;
            finish_grow_result = unsafe { self.finish_grow/*@::<A, 'a>@*/(cap, elem_layout) };
        }
        //@ close [f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        //@ close_frac_borrow(f, ref_initialized_(self_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVecInner0(self);
        
        //@ open_points_to(self);
        
        //@ mul_mono_l(1, elem_layout.size(), cap);

        // SAFETY: Precondition passed to caller + `current_memory` does the right thing
        match core::ops::Try::branch(finish_grow_result) {
            core::ops::ControlFlow::Break(residual) => {
                //@ let self1 = *self;
                //@ close RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0);
                core::ops::FromResidual::from_residual(residual)
            }
            core::ops::ControlFlow::Continue(ptr) => {
                unsafe {
                    // SAFETY: layout_array would have resulted in a capacity overflow if we tried to allocate more than `isize::MAX` items
                    self.set_ptr_and_cap(ptr, cap);
                    //@ let self1 = *self;
                    //@ std::alloc::alloc_block_in_aligned(ptr.as_ptr() as *u8);
                    //@ std::num::niche_types::UsizeNoHighBit_as_inner_new(cap);
                    //@ mul_zero(elem_layout.size(), cap);
                    //@ assert 0 <= self0.cap.as_inner();
                    //@ assert 0 <= logical_capacity(self0.cap, elem_layout.size());
                    //@ assert cap != 0;
                    //@ std::alloc::Layout_inv(elem_layout);
                    //@ assert 0 <= cap * elem_layout.size();
                    //@ assert cap * elem_layout.size() <= isize::MAX - isize::MAX % elem_layout.align();
                    //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, cap);
                    //@ assert ptr.as_ptr() as usize % Layout::from_size_align(cap * elem_layout.size(), elem_layout.align()).align() == 0;
                    //@ std::alloc::Layout_align_Layout_from_size_align(cap * elem_layout.size(), elem_layout.align());
                    //@ close RawVecInner::<A>(t, self1, elem_layout, alloc_id, ptr.as_ptr() as *u8, cap);
                }
                Ok(())
            }
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be greater than the current capacity
    // not marked inline(never) since we want optimizers to be able to observe the specifics of this
    // function, see tests/codegen-llvm/vec-reserve-extend.rs.
    #[cold]
    unsafe fn finish_grow<'a>(
        &'a self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<NonNull<[u8]>, TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        1 <= elem_layout.size() &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        [_]RawVecInner_share_('a, t, self, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*& [?q]lifetime_token('a) &*&
        [_]frac_borrow('a, ref_initialized_(self)) &*&
        if capacity0 * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
        } &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs) &*&
        capacity0 <= cap;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        match result {
            Result::Ok(new_ptr) =>
                elem_layout.repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
                alloc_block_in(alloc_id, new_ptr.as_ptr() as *u8, allocLayout) &*&
                array_at_lft_(alloc_id.lft, new_ptr.as_ptr() as *u8, cap * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs &*&
                cap * elem_layout.size() <= isize::MAX &*&
                std::alloc::is_valid_layout(cap * elem_layout.size(), elem_layout.align()) == true,
            Result::Err(e) =>
                if capacity0 * elem_layout.size() == 0 {
                    true
                } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                } &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs) &*&
                <collections::TryReserveError>.own(currentThread, e)
        };
    @*/
    {
        //@ std::alloc::Layout_inv(elem_layout);
        let new_layout = layout_array(cap, elem_layout)?;
        //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, cap);

        //@ open RawVecInner_share_('a, t, self, elem_layout, alloc_id, ptr0, capacity0);
        //@ std::alloc::Layout_inv(elem_layout);
        /*@
        if capacity0 * elem_layout.size() != 0 {
            let elemLayout = elem_layout;
            assert elemLayout.repeat(capacity0) == some(pair(?allocLayout, ?stride));
            std::alloc::Layout_repeat_some_size_aligned(elemLayout, capacity0);
            std::alloc::Layout_inv(allocLayout);
        }
        @*/
        //@ std::alloc::Layout_size_Layout_from_size_align(capacity0 * elem_layout.size(), elem_layout.align());
        //@ std::alloc::Layout_align_Layout_from_size_align(capacity0 * elem_layout.size(), elem_layout.align());
        //@ open_frac_borrow('a, RawVecInner_frac_borrow_content(self, elem_layout, ptr0, capacity0), q/2);
        //@ open [?f1]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr0, capacity0)();
        //@ let cap0 = (*self).cap;
        //@ std::num::niche_types::UsizeNoHighBit_inv(cap0);
        //@ close [f1]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr0, capacity0)();
        //@ close_frac_borrow(f1, RawVecInner_frac_borrow_content(self, elem_layout, ptr0, capacity0));
        //@ mul_mono_l(1, elem_layout.size(), cap0.as_inner());
        //@ mul_mono_l(1, elem_layout.size(), cap);
        //@ mul_mono_l(capacity0, cap, elem_layout.size());

        // SAFETY: Upheld by caller.
        let memory = if let Some((ptr, old_layout)) = unsafe { self.current_memory(elem_layout) } {
            // FIXME(const-hack): switch to `debug_assert_eq`
            // debug_assert!(old_layout.align() == new_layout.align());
            if cfg!(debug_assertions) { //~allow_dead_code
                if !(old_layout.align() == new_layout.align()) {
                    core::panicking::panic("assertion failed: old_layout.align() == new_layout.align()"); //~allow_dead_code
                }
            };
            // SAFETY: Upheld by caller.
            unsafe {
                // The allocator checks for alignment equality
                hint::assert_unchecked(old_layout.align() == new_layout.align());
                //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, capacity0);
                //@ assert elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride));
                //@ assert allocLayout == old_layout;
                //@ assert ptr.as_ptr() as *u8 == ptr0;
                //@ let alloc_ref = precreate_ref(&(*self).alloc);
                //@ std::alloc::init_ref_Allocator_share::<A>('a, t, alloc_ref);
                //@ open_frac_borrow('a, ref_initialized_::<A>(alloc_ref), q/2);
                //@ open [?f2]ref_initialized_::<A>(alloc_ref)();
                //@ std::alloc::close_Allocator_ref::<'a, A>(t, alloc_ref);
                let r = self.alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout);
                //@ close [f2]ref_initialized_::<A>(alloc_ref)();
                //@ close_frac_borrow(f2, ref_initialized_::<A>(alloc_ref));
                //@ leak Allocator(_, _, _);
                //@ match r { Result::Ok(new_ptr) => { Allocator_grow_keeps_contents(new_ptr.as_ptr() as *u8, bs); } Result::Err(grow_err) => {} } // Allocator::grow axiom, see GROW in check.py.
                r
            }
        } else {
            //@ open array_at_lft_(alloc_id.lft, ptr0, 0, bs);
            //@ let alloc_ref = precreate_ref(&(*self).alloc);
            //@ std::alloc::init_ref_Allocator_share::<A>('a, t, alloc_ref);
            //@ open_frac_borrow('a, ref_initialized_::<A>(alloc_ref), q/2);
            //@ open [?f2]ref_initialized_::<A>(alloc_ref)();
            //@ std::alloc::close_Allocator_ref::<'a, A>(t, alloc_ref);
            let r = self.alloc.allocate/*@::<A, 'a>@*/(new_layout);
            //@ close [f2]ref_initialized_::<A>(alloc_ref)();
            //@ close_frac_borrow(f2, ref_initialized_::<A>(alloc_ref));
            //@ leak Allocator(_, _, _);
            r
        };

        // FIXME(const-hack) return to using `map_err` once `const_closures` is implemented
        let new_layout_ref = &new_layout;
        match memory {
            Ok(ptr) => Ok(ptr),
            Err(err) => {
                let e = AllocError { layout: *new_layout_ref, non_exhaustive: () };
                //@ std::alloc::close_Layout_own(t, new_layout);
                //@ close_tuple_0_own(t);
                //@ close <collections::TryReserveErrorKind>.own(t, e);
                Err(e.into())
            }
        }
    }
}

impl<A: Allocator> RawVecInner<A> {
    #[inline]
    const fn new_in(alloc: A, align: Alignment) -> Self {
        let ptr = NonNull::without_provenance(align.as_nonzero_usize());
        // `cap: 0` means "unallocated". zero-sized types are ignored.
        Self { ptr, cap: ZERO_CAP, alloc }
    }

    #[inline]
    fn try_with_capacity_in(
        capacity: usize,
        alloc: A,
        elem_layout: Layout,
    ) -> Result<Self, TryReserveError> {
        Self::try_allocate_in(capacity, AllocInit::Uninitialized, alloc, elem_layout)
    }

    #[cfg(not(no_global_oom_handling))]
    #[inline]
    fn with_capacity_zeroed_in(capacity: usize, alloc: A, elem_layout: Layout) -> Self {
        match Self::try_allocate_in(capacity, AllocInit::Zeroed, alloc, elem_layout) {
            Ok(res) => res,
            Err(err) => handle_error(err),
        }
    }

    #[inline]
    const unsafe fn from_raw_parts_in(ptr: *mut u8, cap: Cap, alloc: A) -> Self
    /*@
    req exists::<Layout>(?elem_layout) &*&
        Allocator(?t, alloc, ?alloc_id) &*&
        ptr as usize != 0 &*&
        ptr as usize % elem_layout.align() == 0 &*&
        if cap.as_inner() * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(cap.as_inner()) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr, allocLayout)
        };
    @*/
    //@ ens RawVecInner(t, result, elem_layout, alloc_id, ptr, logical_capacity(cap, elem_layout.size()));
    {
        // SAFETY: Upheld by caller.
        let r = Self { ptr: unsafe { NonNull::new_unchecked(ptr) }, cap, alloc };
        //@ std::alloc::Layout_inv(elem_layout);
        /*@
        if cap.as_inner() * elem_layout.size() == 0 {
            std::num::niche_types::UsizeNoHighBit_inv(cap);
            mul_zero(cap.as_inner(), elem_layout.size());
            if elem_layout.size() == 0 {
                div_rem_nonneg_unique(elem_layout.size(), elem_layout.align(), 0, 0);
                std::alloc::Layout_repeat_size_aligned_intro(elem_layout, logical_capacity(cap, elem_layout.size()));
            } else {
                std::alloc::Layout_repeat_0_intro(elem_layout);
            }
        }
        @*/
        //@ close RawVecInner(t, r, elem_layout, alloc_id, ptr, logical_capacity(cap, elem_layout.size()));
        r
    }

    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    const unsafe fn from_nonnull_in(ptr: NonNull<u8>, cap: Cap, alloc: A) -> Self
    /*@
    req exists::<Layout>(?elem_layout) &*&
        Allocator(?t, alloc, ?alloc_id) &*&
        ptr.as_ptr() as usize % elem_layout.align() == 0 &*&
        pointer_within_limits(ptr.as_ptr()) == true &*&
        if cap.as_inner() * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(cap.as_inner()) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr.as_ptr(), allocLayout)
        };
    @*/
    //@ ens RawVecInner(t, result, elem_layout, alloc_id, ptr.as_ptr(), logical_capacity(cap, elem_layout.size()));
    {
        let r = Self { ptr, cap, alloc };
        /*@
        if cap.as_inner() * elem_layout.size() == 0 {
            std::num::niche_types::UsizeNoHighBit_inv(cap);
            std::alloc::Layout_inv(elem_layout);
            mul_zero(cap.as_inner(), elem_layout.size());
            if elem_layout.size() == 0 {
                div_rem_nonneg_unique(elem_layout.size(), elem_layout.align(), 0, 0);
                std::alloc::Layout_repeat_size_aligned_intro(elem_layout, usize::MAX);
            } else {
                std::alloc::Layout_repeat_0_intro(elem_layout);
            }
        }
        @*/
        //@ close RawVecInner(t, r, elem_layout, alloc_id, _, _);
        r
    }

    #[inline]
    const fn ptr<T>(&self) -> *mut T
    //@ req [?f](*self |-> ?v);
    //@ ens [f](*self |-> v) &*& result == v.ptr.as_ptr() as *T;
    /*@
    on_unwind_ens
        ref_readonly_end_token(?inner_r, self, f/2) &*& ref_initialized(inner_r) &*&
        [f/2](*self |-> v) &*& [f/2](*inner_r |-> v);
    @*/
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        open points_to_shared(k, self, ?x);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, mk_points_to(self, x), q);
        open [?g]mk_points_to::<RawVecInner<A>>(self, x)();
        let outcome = call();
        match outcome {
            returning(r) => {}
            unwinding => { assert ref_readonly_end_token(?r, self, _); end_ref_readonly(r); }
        }
        close [g]mk_points_to::<RawVecInner<A>>(self, x)();
        close_frac_borrow(g, mk_points_to(self, x));
    }
    @*/
    {
        //@ let p = precreate_ref(self);
        //@ init_ref_readonly(p, 1/2);
        let r = unsafe { &*(self as *const RawVecInner<A>) }.non_null::<T>();
        //@ end_ref_readonly(p);
        r.as_ptr()
    }

    #[inline]
    const fn non_null<T>(&self) -> NonNull<T>
    //@ req [?f](*self |-> ?v);
    //@ ens [f](*self |-> v) &*& result.as_ptr() == v.ptr.as_ptr() as *T;
    //@ on_unwind_ens [f](*self |-> v);
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        open points_to_shared(k, self, ?x);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, mk_points_to(self, x), q);
        open [?g]mk_points_to::<RawVecInner<A>>(self, x)();
        let outcome = call();
        match outcome {
            returning(r) => { std::ptr::close_NonNull_own::<T>(_t, r); }
            unwinding => {}
        }
        close [g]mk_points_to::<RawVecInner<A>>(self, x)();
        close_frac_borrow(g, mk_points_to(self, x));
    }
    @*/
    {
        //@ open_points_to(self);
        let p = self.ptr;
        //@ std::ptr::NonNull_Sized_as_ptr(v.ptr);
        //@ close_points_to(self, f);
        p.cast()
    }

    #[inline]
    const fn capacity(&self, elem_size: usize) -> usize
    //@ req [?f](*self |-> ?v);
    //@ ens [f](*self |-> v) &*& result == logical_capacity(v.cap, elem_size);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        open points_to_shared(k, self, ?x);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, mk_points_to(self, x), q);
        open [?g]mk_points_to::<RawVecInner<A>>(self, x)();
        let result = call();
        close [g]mk_points_to::<RawVecInner<A>>(self, x)();
        close_frac_borrow(g, mk_points_to(self, x));
    }
    @*/
    {
        //@ open_points_to(self);
        let r = if elem_size == 0 { usize::MAX } else { self.cap.as_inner() };
        //@ close_points_to(self, f);
        r
    }

    #[inline]
    const fn allocator(&self) -> &A {
        &self.alloc
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    const unsafe fn current_memory(&self, elem_layout: Layout) -> Option<(NonNull<u8>, Layout)>
    /*@
    req [_]RawVecInner_share_(?k, ?t, self, elem_layout, ?alloc_id, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k) &*& elem_layout.size() % elem_layout.align() == 0;
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        if capacity * elem_layout.size() == 0 {
            result == std::option::Option::None
        } else {
            result == std::option::Option::Some(?r) &*&
            r.0.as_ptr() == ptr &*&
            r.1 == Layout::from_size_align(capacity * elem_layout.size(), elem_layout.align())
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ open RawVecInner_share_(k, t, self, elem_layout, alloc_id, ptr, capacity);
        //@ open_frac_borrow(k, RawVecInner_frac_borrow_content(self, elem_layout, ptr, capacity), q);
        //@ open [?f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity)();
        //@ std::num::niche_types::UsizeNoHighBit_inv((*self).cap);
        //@ std::alloc::Layout_inv(elem_layout);
        //@ mul_zero(capacity, elem_layout.size());
        if elem_layout.size() == 0 || self.cap.as_inner() == 0 {
            //@ close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity)();
            //@ close_frac_borrow(f, RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity));
            None
        } else {
            // We could use Layout::array here which ensures the absence of isize and usize overflows
            // and could hypothetically handle differences between stride and size, but this memory
            // has already been allocated so we know it can't overflow and currently Rust does not
            // support such types. So we can do better by skipping some checks and avoid an unwrap.
            // SAFETY: Upheld by caller, unless the element size is 0 which is checked against.
            unsafe {
                //@ let elemLayout = elem_layout;
                //@ assert elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride));
                //@ std::alloc::Layout_repeat_some_size_aligned(elem_layout, capacity);
                //@ std::alloc::Layout_inv(allocLayout);
                //@ is_power_of_2_pos(elem_layout.align());
                //@ div_rem_nonneg(isize::MAX, elem_layout.align());
                let alloc_size = elem_layout.size().unchecked_mul(self.cap.as_inner());
                let layout = Layout::from_size_align_unchecked(alloc_size, elem_layout.align());
                let ptr_ = self.ptr;
                //@ close [f]RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity)();
                //@ close_frac_borrow(f, RawVecInner_frac_borrow_content::<A>(self, elem_layout, ptr, capacity));
                Some((ptr_, layout))
            }
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn reserve(&mut self, len: usize, additional: usize, elem_layout: Layout) {
        // Callers expect this function to be very cheap when there is already sufficient capacity.
        // Therefore, we move all the resizing and error-handling logic from grow_amortized and
        // handle_reserve behind a call, while making sure that this function is likely to be
        // inlined as just a comparison and a call if the comparison fails.
        #[cold]
        unsafe fn do_reserve_and_handle<A: Allocator>(
            slf: &mut RawVecInner<A>,
            len: usize,
            additional: usize,
            elem_layout: Layout,
        ) {
            // SAFETY: Precondition passed to caller
            if let Err(err) = unsafe { slf.grow_amortized(len, additional, elem_layout) } {
                handle_error(err);
            }
        }

        if self.needs_to_grow(len, additional, elem_layout) {
            // SAFETY: `needs_to_grow` ensures that `len + additional` is greater than
            // the current capacity, with the other preconditions upheld by our caller.
            unsafe {
                do_reserve_and_handle(self, len, additional, elem_layout);
            }
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    unsafe fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        if self.needs_to_grow(len, additional, elem_layout) {
            // SAFETY: Precondition passed to caller
            unsafe {
                self.grow_amortized(len, additional, elem_layout)?;
            }
        }
        // SAFETY: If we've already grown, we will not need to again immediately after.
        unsafe {
            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!self.needs_to_grow(len, additional, elem_layout));
        }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    unsafe fn reserve_exact(&mut self, len: usize, additional: usize, elem_layout: Layout) {
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.try_reserve_exact(len, additional, elem_layout) } {
            handle_error(err);
        }
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    unsafe fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        if self.needs_to_grow(len, additional, elem_layout) {
            // SAFETY: Precondition passed to caller
            unsafe {
                self.grow_exact(len, additional, elem_layout)?;
            }
        }
        // SAFETY: If we've already grown, we will not need to again immediately after.
        unsafe {
            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!self.needs_to_grow(len, additional, elem_layout));
        }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn shrink_to_fit(&mut self, cap: usize, elem_layout: Layout) {
        // SAFETY: Upheld by caller.
        if let Err(err) = unsafe { self.shrink(cap, elem_layout) } {
            handle_error(err);
        }
    }

    /// # Safety
    ///
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    unsafe fn try_shrink_to_fit(
        &mut self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        // SAFETY: Upheld by caller.
        unsafe { self.shrink(cap, elem_layout) }
    }

    #[inline]
    const fn needs_to_grow(&self, len: usize, additional: usize, elem_layout: Layout) -> bool {
        additional > self.capacity(elem_layout.size()).wrapping_sub(len)
    }

    #[inline]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    const unsafe fn set_ptr_and_cap(&mut self, ptr: NonNull<[u8]>, cap: usize)
    //@ req (*self).ptr |-> _ &*& (*self).cap |-> _ &*& cap <= isize::MAX;
    //@ ens (*self).ptr |-> ptr.as_non_null_ptr() &*& (*self).cap |-> UsizeNoHighBit::new(cap);
    {
        //@ std::ptr::NonNull_new_as_ptr(ptr.as_non_null_ptr());
        // Allocators currently return a `NonNull<[u8]>` whose length matches
        // the size requested. If that ever changes, the capacity here should
        // change to `ptr.len() / size_of::<T>()`.
        self.ptr = ptr.cast();
        // SAFETY: Upheld by caller.
        self.cap = unsafe { Cap::new_unchecked(cap) };
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - The sum of `len` and `additional` must be greater than the current capacity
    unsafe fn grow_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        if elem_layout.size() == 0 {
            // Since we return a capacity of `usize::MAX` when the type size is
            // 0, getting to here necessarily means the `RawVec` is overfull.
            return Err(CapacityOverflow.into());
        }

        let cap = len.checked_add(additional).ok_or(CapacityOverflow)?;

        // SAFETY: preconditions passed to caller
        let ptr = unsafe { self.finish_grow(cap, elem_layout)? };

        // SAFETY: `finish_grow` would have failed if `cap > isize::MAX`
        unsafe { self.set_ptr_and_cap(ptr, cap) };
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    #[inline]
    unsafe fn shrink(&mut self, cap: usize, elem_layout: Layout) -> Result<(), TryReserveError> {
        assert!(cap <= self.capacity(elem_layout.size()), "Tried to shrink to a larger capacity");
        // SAFETY: Just checked this isn't trying to grow
        unsafe { self.shrink_unchecked(cap, elem_layout) }
    }

    /// `shrink`, but without the capacity check.
    ///
    /// This is split out so that `shrink` can inline the check, since it
    /// optimizes out in things like `shrink_to_fit`, without needing to
    /// also inline all this code, as doing that ends up failing the
    /// `vec-shrink-panic` codegen test when `shrink_to_fit` ends up being too
    /// big for LLVM to be willing to inline.
    ///
    /// # Safety
    /// - `cap <= self.capacity()`
    /// - `elem_layout` must be valid for `self`.
    unsafe fn shrink_unchecked(
        &mut self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError> {
        // SAFETY: Precondition passed to caller
        let Some((ptr, layout)) = (unsafe { self.current_memory(elem_layout) }) else {
            return Ok(());
        };

        // If shrinking to 0, deallocate the buffer. We don't reach this point
        // for the T::IS_ZST case since current_memory() will have returned
        // None.
        if cap == 0 {
            // SAFETY: T isn't a ZST if we're here and `ptr` is our pointer that `current_memory`
            // ensures was allocated with `layout`.
            unsafe { self.alloc.deallocate(ptr, layout) };
            self.ptr = NonNull::without_provenance(elem_layout.alignment().as_nonzero_usize());
            self.cap = ZERO_CAP;
        } else {
            // SAFETY: `cap` is less than the previous capacity, which must have fit in an
            // isize already for the non-ZST case. `shrink` is also sound to call since
            // `current_memory` ensures `ptr` and `layout` are correct for the old allocation,
            // while `new_layout` is computed with a smaller size than the old one per the
            // requirement we instate on our callers.
            let ptr = unsafe {
                let new_size = elem_layout.size().unchecked_mul(cap);
                let new_layout = Layout::from_size_align_unchecked(new_size, layout.align());
                self.alloc
                    .shrink(ptr, layout, new_layout)
                    .map_err(|_| AllocError { layout: new_layout, non_exhaustive: () })?
            };
            // SAFETY: if the allocation is valid, then the capacity is too
            unsafe {
                self.set_ptr_and_cap(ptr, cap);
            }
        }
        Ok(())
    }
}

#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const impl<A: [const] Allocator> RawVecInner<A> {
    /// # Safety
    ///
    /// This function deallocates the owned allocation, but does not update `ptr` or `cap` to
    /// prevent double-free or use-after-free. Essentially, do not do anything with the caller
    /// after this function returns.
    /// Ideally this function would take `self` by move, but it cannot because it exists to be
    /// called from a `Drop` impl.
    unsafe fn deallocate(&mut self, elem_layout: Layout) {
        // SAFETY: Caller ensures `elem_layout` is correct for `self`.
        if let Some((ptr, layout)) = unsafe { self.current_memory(elem_layout) } {
            // SAFETY: `current_memory` gives us a pointer with provenance for our allocation
            // and a matching layout. Caller ensures we're not accessed again after deallocating.
            unsafe {
                self.alloc.deallocate(ptr, layout);
            }
        }
    }
}

// Central function for reserve error handling.
#[cfg(not(no_global_oom_handling))]
#[cold]
#[optimize(size)]
#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const fn handle_error(e: TryReserveError) -> ! {
    match e.kind() {
        CapacityOverflow => capacity_overflow(),
        AllocError { layout, .. } => handle_alloc_error(layout),
    }
}

#[inline]
#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const fn layout_array(cap: usize, elem_layout: Layout) -> Result<Layout, TryReserveError>
//@ req thread_token(currentThread);
/*@
ens thread_token(currentThread) &*&
    match result {
        Result::Ok(layout) => elem_layout.repeat(cap) == some(pair(layout, ?stride)),
        Result::Err(err) => <collections::TryReserveError>.own(currentThread, err)
    };
@*/
/*@
safety_proof {
    leak <Layout>.own(_t, elem_layout);
    let result = call();
    match result {
        Result::Ok(layout) => { std::alloc::close_Layout_own(_t, layout); }
        Result::Err(e) => {}
    }
    close <std::result::Result<Layout, collections::TryReserveError>>.own(_t, result);
}
@*/
{
    // This is only used with `elem_layout`s which are those of real rust types,
    // which lets us use the much-simpler `repeat_packed`.
    // debug_assert!(elem_layout.size() == elem_layout.pad_to_align().size());
    if cfg!(debug_assertions) { //~allow_dead_code
        if !(elem_layout.size() == elem_layout.pad_to_align().size()) {
            core::panicking::panic("assertion failed: elem_layout.size() == elem_layout.pad_to_align().size()");
        }
    };

    // FIXME(const-hack) return to using `map` and `map_err` once `const_closures` is implemented
    match elem_layout.repeat_packed(cap) {
        Ok(layout) => {
            //@ std::alloc::Layout_repeat_size_aligned_intro(elem_layout, cap);
            Ok(layout)
        }
        Err(_) => {
            let e = CapacityOverflow;
            //@ close <collections::TryReserveErrorKind>.own(currentThread, e);
            Err(e.into())
        }
    }
}
