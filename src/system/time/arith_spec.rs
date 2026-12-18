//! Creusot specifications for the arithmetic of timestamps.
//!
//! This module is only compiled when verifying sudo-rs with Creusot (i.e. under `cfg(creusot)`);
//! it has no effect on normal builds. See `proofs/README.md`.

use super::{ProcessCreateTime, SystemTime};
use creusot_std::{invariant::Invariant, prelude::*};

/// `n` fits in an `i64`.
#[logic(open(super))]
pub(super) fn in_range(n: Int) -> bool {
    pearlite! { i64::MIN@ <= n && n <= i64::MAX@ }
}

/// The number of nanoseconds that a timestamp stands for.
#[logic(open(super))]
pub(super) fn nanos(time: SystemTime) -> Int {
    pearlite! { time.secs@ * 1_000_000_000 + time.nsecs@ }
}

/// The number of nanoseconds that a timestamp stands for.
#[logic(open(super))]
pub(super) fn process_nanos(time: ProcessCreateTime) -> Int {
    pearlite! { time.secs@ * 1_000_000_000 + time.nsecs@ }
}

/// Timestamps are normalised: the nanoseconds are less than a second.
impl Invariant for SystemTime {
    #[logic(open(crate), prophetic)]
    fn invariant(self) -> bool {
        pearlite! { 0 <= self.nsecs@ && self.nsecs@ < 1_000_000_000 }
    }
}

/// Timestamps are normalised: the nanoseconds are less than a second.
impl Invariant for ProcessCreateTime {
    #[logic(open(crate), prophetic)]
    fn invariant(self) -> bool {
        pearlite! { 0 <= self.nsecs@ && self.nsecs@ < 1_000_000_000 }
    }
}

/// Needed because the types derive `PartialEq` and `PartialOrd`, whose specifications in Creusot
/// are given in terms of the deep model. The derived order is lexicographic, as on pairs.
impl DeepModel for SystemTime {
    type DeepModelTy = (Int, Int);

    #[logic(open(crate))]
    fn deep_model(self) -> Self::DeepModelTy {
        pearlite! { (self.secs@, self.nsecs@) }
    }
}

/// See the `DeepModel` implementation for `SystemTime`.
impl DeepModel for ProcessCreateTime {
    type DeepModelTy = (Int, Int);

    #[logic(open(crate))]
    fn deep_model(self) -> Self::DeepModelTy {
        pearlite! { (self.secs@, self.nsecs@) }
    }
}

extern_spec! {
    impl i64 {
        #[check(ghost)]
        #[requires(rhs@ != 0 && !(self == i64::MIN && rhs@ == -1))]
        #[ensures(result@ == self@.div_euclid(rhs@))]
        fn div_euclid(self, rhs: i64) -> i64;

        #[check(ghost)]
        #[requires(rhs@ != 0 && !(self == i64::MIN && rhs@ == -1))]
        #[ensures(result@ == self@.rem_euclid(rhs@))]
        fn rem_euclid(self, rhs: i64) -> i64;
    }
}
