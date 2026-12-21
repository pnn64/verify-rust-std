// Rustc-only control for the original covariant Vec definition.
use crate::alloc::Allocator;
use crate::vec::Vec;

fn borrow_then_pop<T, A: Allocator>(v: &mut Vec<T, A>, x: T, y: T) -> (T, Option<T>) {
    match v.push_within_capacity(x) {
        Err(original) => (original, Some(y)),
        Ok(slot) => {
            let original = core::mem::replace(slot, y);
            (original, v.pop())
        }
    }
}
