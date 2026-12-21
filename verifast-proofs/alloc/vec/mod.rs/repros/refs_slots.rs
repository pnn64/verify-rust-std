// Retyping and indexing use explicit ghost type arguments at
// each call so the index and cast use the specified reference lifetime.
unsafe fn retype<U, V>(x: *mut U) -> *mut V
//@ req true;
//@ ens result == x as *V;
//@ on_unwind_ens false;
{
    x as *mut V
}

// An ordinary Rust coercion of the value. Transfer exactly one full borrow.
unsafe fn shorten_one<'a, 'b: 'a, T>(s: *mut &'b mut T)
/*@
req points_to_at_lft(?k, s, ?old) &*& [?q]lifetime_token(k) &*&
    full_borrow('b, <T>.full_borrow_content(currentThread, old)) &*&
    lifetime_inclusion('a, 'b) == true &*&
    std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &*&
    std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>();
@*/
/*@
ens [q]lifetime_token(k) &*& points_to_at_lft(k, s as * &'a mut T, old) &*& <&'a mut T>.own(currentThread, old);
@*/
//@ on_unwind_ens false;
{
    //@ open_points_to_at_lft(s, q);
    let long = unsafe { s.read() };
    //@ close_points_to_at_lft(s);
    // Discard the old decoding. Only the backing storage is needed
    // because the next access is a typed write of the moved value.
    //@ open points_to_at_lft(k, s, old);
    //@ to_u8s__at_lft::<&'b mut T>(s);
    //@ from_u8s__at_lft::<&'a mut T>(s as * &'a mut T);
    //@ open_points_to_at_lft_(s as * &'a mut T, q);
    //@ full_borrow_mono('b, 'a, <T>.full_borrow_content(currentThread, old));
    let short: &'a mut T = long;
    //@ close_ref_mut_own::<'a, T>(currentThread, short);
    unsafe { core::ptr::write(retype/*@::<&'b mut T, &'a mut T>@*/(s), short) };
    //@ close_points_to_at_lft(s as * &'a mut T);
}

unsafe fn at<U>(base: *mut U, index: usize) -> *mut U
//@ req pointer_within_limits(base + index) == true &*& index * std::mem::size_of::<U>() <= isize::MAX;
//@ ens result == base + index;
//@ on_unwind_ens false;
{
    unsafe { base.add(index) }
}

unsafe fn shorten_all<'a, 'b: 'a, T>(p: *mut &'b mut T, count: usize)
/*@
req array_at_lft(?k, p, count, ?xs) &*& foreach(xs, exclusive::<'b, T>(currentThread)) &*&
    [?q]lifetime_token(k) &*& lifetime_inclusion('a, 'b) == true &*&
    std::mem::size_of::<&'a mut T>() == std::mem::size_of::<&'b mut T>() &*&
    std::mem::align_of::<&'a mut T>() == std::mem::align_of::<&'b mut T>();
@*/
/*@
ens [q]lifetime_token(k) &*& array_at_lft(k, p as * &'a mut T, count, shorter_refs::<'a, 'b, T>(xs)) &*&
    foreach(shorter_refs::<'a, 'b, T>(xs), own(currentThread));
@*/
//@ on_unwind_ens false;
{
    //@ let t = currentThread;
    //@ let dst = p as * &'a mut T;
    //@ close array_at_lft(k, dst, 0, nil);
    //@ close foreach::<&'a mut T>(nil, own(t));
    let mut i = 0;
    loop {
        /*@
        inv [q]lifetime_token(k) &*& i <= count &*&
            array_at_lft(k, dst, i, ?done) &*& foreach(done, own(t)) &*&
            array_at_lft(k, p + i, count - i, ?rest) &*& foreach(rest, exclusive::<'b, T>(t)) &*&
            append(done, shorter_refs::<'a, 'b, T>(rest)) == shorter_refs::<'a, 'b, T>(xs);
        @*/
        if i == count {
            //@ open array_at_lft(k, p + i, 0, rest);
            //@ open foreach(rest, exclusive::<'b, T>(t));
            break;
        }
        //@ open array_at_lft(k, p + i, count - i, rest);
        //@ open foreach(rest, exclusive::<'b, T>(t));
        //@ assert points_to_at_lft(k, p + i, ?old);
        //@ open exclusive::<'b, T>(t)(old);
        let s = unsafe { at/*@::<&'b mut T>@*/(p, i) };
        unsafe { shorten_one/*@::<'a, 'b, T>@*/(s) };
        //@ close array_at_lft(k, dst + (i + 1), 0, nil);
        //@ close array_at_lft(k, dst + i, 1, [old]);
        //@ array_at_lft_join(dst);
        //@ close own::<&'a mut T>(t)(old);
        //@ close foreach::<&'a mut T>(nil, own(t));
        //@ close foreach::<&'a mut T>([old], own(t));
        //@ foreach_append(done, [old]);
        //@ append_assoc(done, [old], shorter_refs::<'a, 'b, T>(tail(rest)));
        i += 1;
    }
}

// The conversion client starts with explicit full borrows. They
// suffice to recover the ordinary ownership of all source elements.
/*@
lem source_owners<'b, T>(t: thread_id_t, xs: list<&'b mut T>)
    req foreach(xs, exclusive::<'b, T>(t));
    ens foreach(xs, own(t));
{
    open foreach(xs, exclusive::<'b, T>(t));
    match xs {
        nil => {}
        cons(p, rest) => {
            open exclusive::<'b, T>(t)(p);
            close_ref_mut_own::<'b, T>(t, p);
            close own::<&'b mut T>(t)(p);
            source_owners::<'b, T>(t, rest);
        }
    }
    close foreach(xs, own(t));
}
@*/
