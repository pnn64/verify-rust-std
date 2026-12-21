// Public fields give this local pair the default structural ownership rule.
// Both fields may own values with destructors.
pub struct Returned<T, U> {
    pub original: T,
    pub popped: U,
}
