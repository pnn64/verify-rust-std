// Rustc-only checks, appended inside the temporary loans module.
// The loan can be shortened. Its two underlying type arguments stay fixed.
fn shorten<'a, 'b: 'a, T, A: Allocator>(loan: Loan<'b, T, A>) -> Loan<'a, T, A> {
    loan
}

fn send_if_components_send<'a, T: Send + 'a, A: Allocator + Send + 'a>() {
    fn check_send<U: Send>() {}
    check_send::<Loan<'a, T, A>>();
}

#[cfg(invalid_view)]
fn extend<'a, 'b: 'a, T, A: Allocator>(loan: Loan<'a, T, A>) -> Loan<'b, T, A> {
    loan
}

#[cfg(invalid_view)]
fn send_without_element_bound<'a, T: 'a, A: Allocator + Send + 'a>() {
    fn check_send<U: Send>() {}
    check_send::<Loan<'a, T, A>>();
}

#[cfg(invalid_view)]
fn send_without_allocator_bound<'a, T: Send + 'a, A: Allocator + 'a>() {
    fn check_send<U: Send>() {}
    check_send::<Loan<'a, T, A>>();
}

// Exercise both safe methods with no constraints on T or allocator lifetimes.
fn via_view<T, A: Allocator>(v: &mut Vec<T, A>, x: T, y: T) -> (T, Option<T>) {
    fn view<T, A: Allocator>(v: &mut Vec<T, A>) -> Loan<'_, T, A> {
        Loan { ptr: v, _t: PhantomData, _a: PhantomData }
    }

    match view(v).push(x) {
        Err(original) => (original, Some(y)),
        Ok(slot) => {
            #[cfg(invalid_view)]
            let _overlap = view(v).pop();
            let original = core::mem::replace(slot, y);
            (original, view(v).pop())
        }
    }
}

// A returned slot borrows the view only until its last use.
fn borrow_view<'a, 'b, T, A: Allocator>(
    view: &'a mut Loan<'b, T, A>, value: T,
) -> Result<&'a mut T, T> {
    view.push_borrowed(value)
}

#[cfg(invalid_reborrow)]
fn escape_view<'a, 'b, T, A: Allocator>(
    view: &'a mut Loan<'b, T, A>, value: T,
) -> Result<&'b mut T, T> {
    view.push_borrowed(value)
}

#[cfg(invalid_reborrow)]
fn overlap_view<T, A: Allocator>(view: &mut Loan<'_, T, A>, x: T, y: T, z: T) {
    if let Ok(slot) = view.push_borrowed(x) {
        let _ = view.push_borrowed(y);
        *slot = z;
    }
}
