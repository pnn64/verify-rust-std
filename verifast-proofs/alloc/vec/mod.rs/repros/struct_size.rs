#![no_std]

// Diagnostic only. The size claim below is intentionally false.
#[repr(transparent)]
pub struct Wrapped<T> {
    pub value: T,
}

/*@
lem positive<T>()
    req true;
    ens std::mem::size_of::<Wrapped<T>>() > 0;
{}
@*/

#[cfg(test)]
mod tests {
    #[repr(align(64))]
    struct Payload;

    impl Drop for Payload {
        fn drop(&mut self) {}
    }

    #[test]
    fn zero_sized_destructor() {
        use core::mem::{align_of, needs_drop, size_of};
        type Item = super::Wrapped<Payload>;
        assert_eq!(size_of::<Item>(), 0);
        assert_eq!(align_of::<Item>(), 64);
        assert!(needs_drop::<Item>());
    }
}
