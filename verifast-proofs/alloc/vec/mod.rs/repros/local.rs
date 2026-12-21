// The Rust reference stays inside the call to exchange. The borrow of
// the vector can last longer. Both unwind clauses come from public push.
fn exchange<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, replacement: T)
    -> Returned<T, Option<T>>
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?q]lifetime_token('a) &*& full_borrow('a, contents::<T, A>(t, x)) &*&
    <T>.own(t, value) &*& <T>.own(t, replacement);
@*/
/*@
ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
    <T>.own(t, result.original) &*& <std::option::Option<T>>.own(t, result.popped);
@*/
/*@
FAILURE
@*/
/*@
safety_proof {
    vec::split_receiver::<T, A>('a, _t, x);
    let outcome = call();
    match outcome {
        returning(r) => {
            close <returned::Returned<T, std::option::Option<T>>>.own(_t, r);
        }
        unwinding => { vec::unwind_push(_t, x, 'a, _q_a); }
    }
}
@*/
{
    let mut input = Some(value);
    // On a push unwind both Options contain None. Initializing output
    // here also keeps its cleanup in scope across the local lifetime.
    let mut output = None;
    {
        //@ let_lft 'access = func_lft;
        //@ close <std::option::Option<T>>.own(t, Option::None);
        //@ close <std::option::Option<returned::Returned<T, std::option::Option<T>>>>.own(t, Option::None);
        output = Some(match forward/*@::<T, A, 'access>@*/(x, input.take().unwrap()) {
            Err(original) => {
                //@ close <std::option::Option<T>>.own(t, Option::Some(replacement));
                Returned { original, popped: Some(replacement) }
            }
            Ok(slot) => {
                //@ let cell = <T>.full_borrow_content(t, slot);
                //@ open_full_borrow(1/2, func_lft, cell);
                //@ open_full_borrow_content(t, slot);
                let original = core::mem::replace(slot, replacement);
                //@ close_full_borrow_content(t, slot);
                //@ close_full_borrow(cell);
                //@ leak full_borrow(func_lft, cell);
                //@ close <std::option::Option<T>>.own(t, Option::None);
                Returned { original, popped: None }
            }
        });
    }
    //@ close <std::option::Option<returned::Returned<T, std::option::Option<T>>>>.own(t, Option::None);
    output.take().unwrap()
}

// The driver supplies the ordinary borrow, child and unwind clauses
// from closed_client.rs. The independent version takes &mut Vec directly.
// BODY
{
    let x = view.ptr;
    let mut input = Some(Returned { original: value, popped: replacement });
    let mut output;
    let mut unused;
    {
        //@ let_lft 'child = k;
        //@ close <std::option::Option<returned::Returned<T, T>>>.own(t, Option::None);
        let values = input.take().unwrap();
        let pair = exchange/*@::<T, A, 'child>@*/(x, values.original, values.popped);
        output = Some(pair.original);
        unused = pair.popped;
    }
    //@ end_child('a, local, receiver, q);
    //@ close <std::option::Option<T>>.own(t, Option::None);
    let original = output.take().unwrap();
    //@ close <std::option::Option<T>>.own(t, Option::None);
    let popped = match unused.take() {
        None => {
            //@ open <std::option::Option<T>>.own(t, Option::None);
            //@ open_full_borrow(q, 'a, receiver);
            let result = x.pop();
            //@ close_full_borrow(receiver);
            result
        }
        Some(replacement) => {
            Some(replacement)
        }
    };
    Returned { original, popped }
}
