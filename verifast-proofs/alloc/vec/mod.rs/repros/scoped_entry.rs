// Test-only adapter for entry.rs. The prototype in scoped_entry.rsspec
// is verified before it is used. See LICENSE-VeriFast for the borrow rules.
/*@
pred plain<'s, T, A, V>(t: thread_id_t, p: *V) =
    full_borrow('s, contents::<T, A>(t, p as *Vec<T, A>));

// CHILD
@*/

// HELPERS

// SAFETY: p must give unique access to a Vec<T, A> for 's. The checked
// contract supplies this borrow and requires A to outlive the access.
// V lets the prototype name the pointer without redeclaring Vec.
unsafe fn perform<'s, T, A: Allocator + 's, V>(p: *mut V, value: T, replacement: T) -> (T, T)
// CONTRACT
/*@
safety_proof {
    let t = currentThread;
    let x = p as *Vec<T, A>;
    open plain::<'s, T, A, V>(t, p);
    let e = Entry::<'s, T, A> { ptr: x as *_ };
    local_entry::<'s, T, A>('s, t, e);
    begin_entry::<'s, T, A>(t, e);
    assert ghost_cell::<lifetime_t>(?key, _);
    // RESTORE
    finish_entry('s, t, x, key);
}
@*/
{
    // SAFETY: recast preserves the address and moves both inputs.
    let (ptr, first, second): (*mut Vec<T, A>, T, T) =
        unsafe { recast/*@::<V, Vec<T, A>, T>@*/(p, value, replacement) };
    // SAFETY: the functional contract gives the typed header at ptr.
    let e = Entry { ptr: unsafe { &mut *ptr }, local: PhantomData };
    let items = exchange/*@::<T, A, 's>@*/(e, first, second);
    // SAFETY: the checked exchange returns both values and their owners.
    unsafe { unpack(items.original, items.popped) }
}

// CALLERS

// Use the call duration. Its inclusion in the type lifetime of A
// does not imply the same for the incoming 'b. The empty options
// carry non-Copy values across the local ghost lifetime block.
fn inside<'b, T, A: Allocator>(loan: Loan<'b, T, A>, value: T, replacement: T) -> Returned<T, T>
/*@
req thread_token(currentThread) &*& full_borrow('b, contents::<T, A>(currentThread, loan.ptr)) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement) &*&
    result.original == value &*& result.popped == replacement;
@*/
//@ on_unwind_ens thread_token(currentThread);
/*@
safety_proof {
    open <Loan<'b, T, A>>.own(_t, loan);
    let outcome = call();
    match outcome {
        returning(pair) => { close <returned::Returned<T, T>>.own(_t, pair); }
        unwinding => {}
    }
}
@*/
{
    let x = loan.ptr;
    let mut input = Some(Returned { original: value, popped: replacement });
    let mut output = None;
    //@ full_borrow_mono('b, func_lft, contents::<T, A>(currentThread, x));
    {
        //@ let_lft 's = func_lft;
        //@ close plain::<'s, T, A, Vec<T, A>>(currentThread, x);
        //@ close <std::option::Option<returned::Returned<T, T>>>.own(currentThread, Option::None);
        //@ close <std::option::Option<(T, T)>>.own(currentThread, Option::None);
        let pair = input.take().unwrap();
        // SAFETY: the pointer type is unchanged. The entire vector is
        // lent for this call and the result contains no reference to it.
        output = Some(unsafe {
            perform::<'_, T, A, _>/*@::<'s, T, A, Vec<T, A>>@*/(x, pair.original, pair.popped)
        });
    }
    //@ close <std::option::Option<(T, T)>>.own(currentThread, Option::None);
    let (a, b) = output.take().unwrap();
    Returned { original: a, popped: b }
}

// Give only the child to inside. The normal path returns the same
// mutable reference with the owned inputs. On unwind the prototype
// must end the child before giving the borrow back to the lender.
fn scoped<'a, T, A: Allocator>(view: Loan<'a, T, A>, value: T, replacement: T)
    -> Returned<Loan<'a, T, A>, Returned<T, T>>
/*@
req thread_token(?t) &*& t == currentThread &*&
    exists::<lifetime_t>(?local) &*& exists::<real>(?q) &*& 0 < q &*& q <= 1 &*&
    end_reborrow_token(?k, 'a, ?receiver) &*& k == lifetime_intersection('a, local) &*&
    receiver == contents::<T, A>(t, view.ptr) &*&
    [q]lifetime_token(k) &*& full_borrow(k, receiver) &*&
    (if q < 1 { [1 - q]saved(local) } else { true }) &*&
    <T>.own(t, value) &*& <T>.own(t, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    full_borrow('a, contents::<T, A>(t, view.ptr)) &*&
    result.original.ptr == view.ptr &*& result.popped.original == value &*& result.popped.popped == replacement &*&
    <T>.own(t, value) &*& <T>.own(t, replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*&
    end_reborrow_token(k, 'a, receiver) &*& [q]lifetime_token(k) &*&
    (if q < 1 { [1 - q]saved(local) } else { true });
@*/
/*@
safety_proof {
    open <Loan<'a, T, A>>.own(_t, view);
    let receiver = contents::<T, A>(_t, view.ptr);
    let q = _q_a;
    let local = begin_lifetime();
    let k = lifetime_intersection('a, local);
    lifetime_token_inv('a);
    close exists(local);
    close exists(q);
    if q < 1 { close [1 - q]saved(local); }
    close_lifetime_intersection_token(q, 'a, local);
    reborrow(k, 'a, receiver);
    let outcome = call();
    match outcome {
        returning(pair) => {
            close <Loan<'a, T, A>>.own(_t, pair.original);
            close <returned::Returned<T, T>>.own(_t, pair.popped);
            close <returned::Returned<Loan<'a, T, A>, returned::Returned<T, T>>>.own(_t, pair);
        }
        unwinding => {
            end_child('a, local, receiver, q);
            leak full_borrow('a, receiver);
        }
    }
}
@*/
{
    let mut input = Some(Returned { original: value, popped: replacement });
    let mut output = None;
    {
        //@ let_lft 'b = k;
        // Both containers are empty if inside unwinds.
        //@ close <std::option::Option<returned::Returned<T, T>>>.own(t, Option::None);
        //@ close <std::option::Option<returned::Returned<T, T>>>.own(currentThread, Option::None);
        let pair = input.take().unwrap();
        let child = Loan { ptr: &mut *view.ptr, _t: PhantomData, _a: PhantomData };
        output = Some(inside/*@::<T, A, 'b>@*/(child, pair.original, pair.popped));
    }
    //@ end_child('a, local, receiver, q);
    //@ close <std::option::Option<returned::Returned<T, T>>>.own(t, Option::None);
    Returned { original: view, popped: output.take().unwrap() }
}
