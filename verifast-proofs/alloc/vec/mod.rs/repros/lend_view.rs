// Expose the checked caller through a consuming Loan. The temporary
// vector must never unwind past its owner, so this is an abort-only test.
#[cfg(panic = "abort")]
fn through_allocator<'b, T, A: Allocator>(view: Loan<'b, T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('b) &*&
    Loan_own::<'b, T, A>(currentThread, view) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('b) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == Option::Some(replacement);
@*/
//@ on_unwind_ens false;
/*@
safety_proof {
    let pair = call();
    close <std::option::Option<T>>.own(_t, pair.popped);
    close <returned::Returned<T, std::option::Option<T>>>.own(_t, pair);
}
@*/
{
    //@ let t = currentThread;
    //@ open Loan_own::<'b, T, A>(t, view);
    //@ open exists::<lifetime_t>(?r);
    //@ open_full_borrow_strong_('b, contents(t, view.ptr, r));
    //@ open contents::<T, A>(t, view.ptr, r)();
    let pair = unsafe { crate::vec::existing(view.ptr, value, replacement) };
    //@ close contents::<T, A>(t, view.ptr, r)();
    //@ finish('b, t, view.ptr, r);
    pair
}
