// Rustc controls appended only to a copy using the actual public methods.
fn send_slot<'a, T: Send + 'a, A>() {
    fn require_send<S: Send>() {}
    require_send::<Slot<'a, T, A>>();
}

fn shorter<'a, 'b: 'a, T, A>(s: Slot<'b, T, A>) -> Slot<'a, T, A> {
    s
}

#[cfg(invalid_slot)]
fn overlong<'a, 'b: 'a, T, A>(s: Slot<'a, T, A>) -> Slot<'b, T, A> {
    s
}

#[cfg(invalid_slot)]
fn wrong_allocator<'a, 'b: 'a, T, A>(s: Slot<'a, T, &'b A>) -> Slot<'a, T, &'a A> {
    s
}

#[cfg(invalid_slot)]
fn unsendable<'a, T: 'a, A>() {
    fn require_send<S: Send>() {}
    require_send::<Slot<'a, T, A>>();
}

#[cfg(invalid_slot)]
fn overlap<T, A: Allocator>(x: &mut Vec<T, A>, value: T, next: T) {
    if let Ok(s) = acquire(x, value) {
        let _ = x.pop();
        let _ = core::mem::replace(s.ptr, next);
    }
}

// The same region can serve as both the borrow and the result region
// when the caller can supply evidence for the entire borrow.
fn full_return<'a, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, permit: Permit<'a, A>)
    -> Result<&'a mut T, T>
{
    issue(x, value, permit)
}

#[cfg(invalid_slot)]
fn outlive_permit<'a: 'k, 'k, T, A: Allocator>(x: &'a mut Vec<T, A>, value: T, permit: Permit<'k, A>)
    -> Result<&'a mut T, T>
{
    issue(x, value, permit)
}

#[cfg(invalid_slot)]
fn overlap_ref<T, A: Allocator>(x: &mut Vec<T, A>, value: T, next: T, permit: Permit<'_, A>) {
    if let Ok(ptr) = issue(x, value, permit) {
        let _ = x.pop();
        let _ = core::mem::replace(ptr, next);
    }
}

#[cfg(invalid_slot)]
fn change_allocator<'a, 'b: 'a, 'k, A>(permit: Permit<'k, &'b A>) -> Permit<'k, &'a A> {
    permit
}
