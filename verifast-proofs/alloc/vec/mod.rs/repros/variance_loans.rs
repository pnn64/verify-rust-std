use crate::alloc::Allocator;
use crate::vec::Vec;

// Type coercion before taking the exclusive loan.
fn by_value<'a, 'b: 'a, T, A: Allocator>(v: Vec<&'b T, &'b A>) -> Vec<&'a T, &'a A> {
    v
}

#[cfg(shorten_loan)]
fn element<'a, 'b: 'a, 's, T, A: Allocator>(
    v: &'s mut Vec<&'b T, A>,
) -> &'s mut Vec<&'a T, A> {
    v
}

#[cfg(shorten_loan)]
fn allocator<'a, 'b: 'a, 's, T, A: Allocator>(
    v: &'s mut Vec<T, &'b A>,
) -> &'s mut Vec<T, &'a A> {
    v
}
