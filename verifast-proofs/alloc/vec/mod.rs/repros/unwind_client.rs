#![no_std]
#![feature(allocator_api, proofs)]
use core::alloc::Allocator;
use core::mem::ManuallyDrop;
use provider::vec::Vec;
use provider::round_trip::Answer;

struct Inputs<T> {
    value: T,
    replacement: T,
}

unsafe fn handle<'a, 'b: 'a, T, A: Allocator>(x: &'b mut Vec<T, A>, mut inputs: ManuallyDrop<Inputs<T>>) -> Answer<T>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('a, 'b) == true &*&
    lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
    provider::vec::ready(currentThread, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare) &*&
    <T>.own(currentThread, inputs.value) &*& <T>.own(currentThread, inputs.replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('b) &*&
    provider::vec::returned_buffer(currentThread, x, v, id, p, cap, n, xs,
                           if n == cap { spare } else { cons(some(inputs.replacement), tail(spare)) }, 'b) &*&
    <provider::round_trip::Answer<T>>.own(currentThread, result) &*&
    result == provider::round_trip::answer(inputs.value, inputs.replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& [q]lifetime_token('b) &*&
    provider::vec::returned_buffer(currentThread, x, v, id, p, cap, n, xs, ?after, 'b) &*&
    (after == spare || n < cap && after == cons(some(inputs.replacement), tail(spare))) == true;
@*/
{
    // Move the input aggregate once. No path drops the old storage.
    let place = &mut *inputs;
    //@ close_points_to(place);
    let pair = unsafe { core::ptr::read(place) };
    //@ open_points_to(place);
    let w = unsafe { provider::vec::lend::<'a, 'b, T, A>/*@::<'a, 'b, T, A>@*/(x) };
    // Suppress destruction before the first potentially unwinding
    // operation on the temporary header. Only the original Vec may drop it.
    let mut shield = ManuallyDrop::new(w);
    unsafe { provider::round_trip::apply/*@::<T, A, 'a>@*/(&mut *shield, pair.value, pair.replacement) }
}

// The function lifetime fits both 'b and the lifetime of A. The
// caller supplies no relation between 'b and the lifetime of A.
unsafe fn scope<'b, T, A: Allocator>(x: &'b mut Vec<T, A>, inputs: ManuallyDrop<Inputs<T>>) -> Answer<T>
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('b) &*&
    provider::vec::ready(currentThread, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare) &*&
    <T>.own(currentThread, inputs.value) &*& <T>.own(currentThread, inputs.replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('b) &*&
    provider::vec::returned_buffer(currentThread, x, v, id, p, cap, n, xs,
                           if n == cap { spare } else { cons(some(inputs.replacement), tail(spare)) }, 'b) &*&
    <provider::round_trip::Answer<T>>.own(currentThread, result) &*&
    result == provider::round_trip::answer(inputs.value, inputs.replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& [q]lifetime_token('b) &*&
    provider::vec::returned_buffer(currentThread, x, v, id, p, cap, n, xs, ?after, 'b) &*&
    (after == spare || n < cap && after == cons(some(inputs.replacement), tail(spare))) == true;
@*/
{
    let mut answer = None;
    {
        //@ let_lft 'a = func_lft;
        //@ close <std::option::Option<provider::round_trip::Answer<T>>>.own(currentThread, std::option::Option::None);
        answer = Some(unsafe { handle/*@::<'a, 'b, T, A>@*/(x, inputs) });
    }
    //@ close <std::option::Option<provider::round_trip::Answer<T>>>.own(currentThread, std::option::Option::None);
    answer.take().unwrap()
}

// The lender starts with an ordinary borrowed vector. No allocation
// lifetime premise or reference allocator permission is required.
struct Access<'x, T, A: Allocator> {
    ptr: &'x mut Vec<T, A>,
    local: core::marker::PhantomData<*mut ()>,
}

/*@
pred scope_token(outer: lifetime_t, f: real) = [f]lifetime_token(outer);

pred_ctor contents<T, A>(t: thread_id_t, x: *provider::vec::Vec<T, A>)() =
    provider::vec::ready(t, x, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare);

pred<'x, T, A> <Access<'x, T, A>>.own(t, view) =
    full_borrow('x, contents(t, view.ptr));

lem Access_own_mono<'x0, 'x1, T, A>()
    req type_interp::<T>() &*& type_interp::<A>() &*& Access_own::<'x0, T, A>(?t, ?view) &*& lifetime_inclusion('x1, 'x0) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& Access_own::<'x1, T, A>(t, Access::<'x1, T, A> { ptr: view.ptr as *_ });
{
    open Access_own::<'x0, T, A>(t, view);
    full_borrow_mono('x0, 'x1, contents(t, view.ptr));
    close Access_own::<'x1, T, A>(t, Access::<'x1, T, A> { ptr: view.ptr as *_ });
}
@*/

fn run<'x, T, A: Allocator>(view: Access<'x, T, A>, value: T, replacement: T) -> Answer<T>
/*@
req thread_token(currentThread) &*& scope_token(?outer, ?f) &*&
    lifetime_inclusion(outer, 'x) == true &*&
    provider::vec::ready(currentThread, view.ptr, ?v, ?id, ?p, ?cap, ?n, ?xs, ?spare) &*&
    <T>.own(currentThread, value) &*& <T>.own(currentThread, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [f]lifetime_token(outer) &*&
    provider::vec::returned_buffer(currentThread, view.ptr, v, id, p, cap, n, xs,
                                   if n == cap { spare } else { cons(some(replacement), tail(spare)) }, outer) &*&
    <provider::round_trip::Answer<T>>.own(currentThread, result) &*&
    result == provider::round_trip::answer(value, replacement);
@*/
/*@
on_unwind_ens thread_token(currentThread) &*& [f]lifetime_token(outer) &*&
    provider::vec::returned_buffer(currentThread, view.ptr, v, id, p, cap, n, xs, ?after, outer) &*&
    (after == spare || n < cap && after == cons(some(replacement), tail(spare))) == true;
@*/
/*@
safety_proof {
    lifetime_token_inv('x);
    open <Access<'x, T, A>>.own(_t, view);
    let receiver = contents(_t, view.ptr);
    open_full_borrow(_q_x/2, 'x, receiver);
    open contents::<T, A>(_t, view.ptr)();
    assert provider::vec::ready(_t, view.ptr, ?start, ?allocation, ?base, ?capacity, ?size, ?prefix, ?bits);
    let long = begin_lifetime();
    let b = lifetime_intersection('x, long);
    close_lifetime_intersection_token(_q_x/2, 'x, long);
    close scope_token(b, _q_x/2);
    let outcome = call();
    open_lifetime_intersection_token(_q_x/2, 'x, long);
    end_lifetime(long);
    lifetime_intersection_symm('x, long);
    close_lifetime_intersection_dead_token(long, 'x);
    provider::vec::resume(_t, view.ptr);
    assert provider::vec::ready(_t, view.ptr, ?restored, allocation, base, capacity, size, prefix, ?now);
    assert provider::vec::same_header(start, restored) == true;
    match outcome {
        returning(pair) => {
            assert pair == provider::round_trip::answer(value, replacement);
            assert now == if size == capacity { bits } else { cons(some(replacement), tail(bits)) };
        }
        unwinding => {
            assert now == bits || size < capacity && now == cons(some(replacement), tail(bits));
        }
    }
    close contents::<T, A>(_t, view.ptr)();
    close_full_borrow(receiver);
    leak full_borrow('x, receiver);
}
@*/
{
    // No implicit cleanup of T or Answer crosses a ghost lifetime
    // boundary. The two typed reads move initialized aggregates once.
    let inputs = ManuallyDrop::new(Inputs { value, replacement });
    let mut result;
    //@ open scope_token(outer, f);
    {
        //@ let_lft 'b = outer;
        result = ManuallyDrop::new(unsafe { scope/*@::<T, A, 'b>@*/(view.ptr, inputs) });
    }
    let addr = &mut *result;
    unsafe { core::ptr::read(addr) }
}
