#![no_std]

// Distinguish an implicit MIR Drop terminator from a call to mem::drop.
// The separate diagnostic changes just one unwind clause at a time.
pub fn implicit<T>(value: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, value);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
}

pub fn explicit<T>(value: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, value);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    core::mem::drop(value)
}

pub fn assign<'a, T>(slot: &'a mut T, value: T)
//@ req thread_token(currentThread) &*& *slot |-> ?old &*& <T>.own(currentThread, old) &*& <T>.own(currentThread, value);
//@ ens thread_token(currentThread) &*& *slot |-> value &*& <T>.own(currentThread, value);
//@ on_unwind_ens thread_token(currentThread) &*& *slot |-> value &*& <T>.own(currentThread, value);
/*@
safety_proof {
    let cell = <T>.full_borrow_content(_t, slot);
    open_full_borrow(_q_a, 'a, cell);
    open_full_borrow_content(_t, slot);
    let outcome = call();
    close_full_borrow_content(_t, slot);
    close_full_borrow(cell);
    leak full_borrow('a, cell);
}
@*/
{
    *slot = value;
}

pub fn exchange<'a, T>(slot: &'a mut T, value: T)
//@ req thread_token(currentThread) &*& *slot |-> ?old &*& <T>.own(currentThread, old) &*& <T>.own(currentThread, value);
//@ ens thread_token(currentThread) &*& *slot |-> value &*& <T>.own(currentThread, value);
//@ on_unwind_ens thread_token(currentThread) &*& *slot |-> value &*& <T>.own(currentThread, value);
/*@
safety_proof {
    let cell = <T>.full_borrow_content(_t, slot);
    open_full_borrow(_q_a, 'a, cell);
    open_full_borrow_content(_t, slot);
    let outcome = call();
    close_full_borrow_content(_t, slot);
    close_full_borrow(cell);
    leak full_borrow('a, cell);
}
@*/
{
    core::mem::drop(core::mem::replace(slot, value));
}

// Runtime witness for the compiler behavior only. The proof inputs are
// generic and the test harness is built separately with rustc --test.
#[cfg(test)]
extern crate std;

#[test]
fn destructor_panic() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    struct Item(bool);
    impl Drop for Item {
        fn drop(&mut self) {
            if self.0 {
                panic!("old element")
            }
        }
    }

    assert!(catch_unwind(|| implicit(Item(true))).is_err());
    assert!(catch_unwind(|| explicit(Item(true))).is_err());
    for operation in [assign::<Item>, exchange::<Item>] {
        let mut slot = Item(true);
        let result = catch_unwind(AssertUnwindSafe(|| operation(&mut slot, Item(false))));
        assert!(result.is_err());
        assert!(!slot.0);
    }
}
