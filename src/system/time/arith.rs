//! The arithmetic of timestamps.
//!
//! This module is self-contained on purpose: it is verified with Creusot (see
//! `proofs/README.md`), which compiles it on its own. The specifications are
//! `cfg_attr(creusot, ..)` attributes, which have no effect on normal builds; the logical
//! definitions they refer to are in `arith_spec.rs`, which is only compiled when verifying.

use std::{
    ops::{Add, Sub},
    time::Duration,
};

#[cfg(creusot)]
#[path = "arith_spec.rs"]
mod spec;

// Not `creusot_std::prelude::*`, as that would shadow the derive macros.
#[cfg(creusot)]
use creusot_std::macros::{ensures, requires};

/// A timestamp relative to `CLOCK_BOOTTIME`.
// When verifying, the comparisons are derived with `creusot-std`'s equivalent macros, which also
// prove them; Creusot cannot relate those derived by the standard library to their specifications.
#[derive(Debug, Clone, Copy, Eq)]
#[cfg_attr(not(creusot), derive(PartialEq, PartialOrd, Ord))]
#[cfg_attr(
    creusot,
    derive(
        creusot_std::std::cmp::PartialEq,
        creusot_std::std::cmp::PartialOrd,
        creusot_std::std::cmp::Ord
    )
)]
pub struct SystemTime {
    pub(super) secs: i64,
    pub(super) nsecs: i64,
}

impl SystemTime {
    #[cfg_attr(creusot, requires(spec::in_range(secs@ + nsecs@.div_euclid(1_000_000_000))))]
    #[cfg_attr(creusot, ensures(spec::nanos(result) == secs@ * 1_000_000_000 + nsecs@))]
    pub(crate) fn new(secs: i64, nsecs: i64) -> SystemTime {
        SystemTime {
            secs: secs + nsecs.div_euclid(1_000_000_000),
            nsecs: nsecs.rem_euclid(1_000_000_000),
        }
    }

    // The sum, or `None` if its seconds (or those of `rhs`) do not fit in an `i64`. In the one excluded case, the sum of
    // the seconds is exactly `i64::MAX`, and the nanoseconds carry: `SystemTime::new` overflows.
    #[cfg_attr(creusot, requires(!(self.secs@ + rhs@ / 1_000_000_000 == i64::MAX@
        && self.nsecs@ + rhs@ % 1_000_000_000 >= 1_000_000_000)))]
    #[cfg_attr(creusot, ensures(match result {
        Some(sum) => spec::nanos(sum) == spec::nanos(self) + rhs@,
        None => rhs@ / 1_000_000_000 > i64::MAX@
            || !spec::in_range(self.secs@ + rhs@ / 1_000_000_000),
    }))]
    #[inline]
    fn checked_add(self, rhs: Duration) -> Option<SystemTime> {
        let rhs_secs = rhs.as_secs().try_into().ok()?;
        let rhs_nsecs = rhs.subsec_nanos().into();

        let secs = self.secs.checked_add(rhs_secs)?;
        let nsecs = self.nsecs.checked_add(rhs_nsecs)?;

        Some(SystemTime::new(secs, nsecs))
    }

    // The difference, or `None` if its seconds (or those of `rhs`) do not fit in an `i64`. In the one excluded case, the
    // difference of the seconds is exactly `i64::MIN`, and the nanoseconds borrow:
    // `SystemTime::new` overflows.
    #[cfg_attr(creusot, requires(!(self.secs@ - rhs@ / 1_000_000_000 == i64::MIN@
        && self.nsecs@ - rhs@ % 1_000_000_000 < 0)))]
    #[cfg_attr(creusot, ensures(match result {
        Some(difference) => spec::nanos(difference) == spec::nanos(self) - rhs@,
        None => rhs@ / 1_000_000_000 > i64::MAX@
            || !spec::in_range(self.secs@ - rhs@ / 1_000_000_000),
    }))]
    #[inline]
    fn checked_sub(self, rhs: Duration) -> Option<SystemTime> {
        let rhs_secs = rhs.as_secs().try_into().ok()?;
        let rhs_nsecs = rhs.subsec_nanos().into();

        let secs = self.secs.checked_sub(rhs_secs)?;
        let nsecs = self.nsecs.checked_sub(rhs_nsecs)?;

        Some(SystemTime::new(secs, nsecs))
    }
}

impl Add<Duration> for SystemTime {
    type Output = SystemTime;

    #[cfg_attr(creusot, requires(rhs@ / 1_000_000_000 <= i64::MAX@
        && spec::in_range(self.secs@ + rhs@ / 1_000_000_000)))]
    #[cfg_attr(creusot, requires(!(self.secs@ + rhs@ / 1_000_000_000 == i64::MAX@
        && self.nsecs@ + rhs@ % 1_000_000_000 >= 1_000_000_000)))]
    #[cfg_attr(creusot, ensures(spec::nanos(result) == spec::nanos(self) + rhs@))]
    #[inline]
    fn add(self, rhs: Duration) -> Self::Output {
        self.checked_add(rhs)
            .expect("overflow when adding duration")
    }
}

impl Sub<Duration> for SystemTime {
    type Output = SystemTime;

    #[cfg_attr(creusot, requires(rhs@ / 1_000_000_000 <= i64::MAX@
        && spec::in_range(self.secs@ - rhs@ / 1_000_000_000)))]
    #[cfg_attr(creusot, requires(!(self.secs@ - rhs@ / 1_000_000_000 == i64::MIN@
        && self.nsecs@ - rhs@ % 1_000_000_000 < 0)))]
    #[cfg_attr(creusot, ensures(spec::nanos(result) == spec::nanos(self) - rhs@))]
    #[inline]
    fn sub(self, rhs: Duration) -> Self::Output {
        self.checked_sub(rhs)
            .expect("overflow when subtracting duration")
    }
}

/// A timestamp relative to `CLOCK_BOOTTIME` on Linux and relative to `CLOCK_REALTIME` on FreeBSD.
// See `SystemTime` for the derived comparisons.
#[derive(Debug, Clone, Copy, Eq)]
#[cfg_attr(not(creusot), derive(PartialEq, PartialOrd, Ord))]
#[cfg_attr(
    creusot,
    derive(
        creusot_std::std::cmp::PartialEq,
        creusot_std::std::cmp::PartialOrd,
        creusot_std::std::cmp::Ord
    )
)]
pub struct ProcessCreateTime {
    pub(super) secs: i64,
    pub(super) nsecs: i64,
}

impl ProcessCreateTime {
    #[cfg_attr(creusot, requires(spec::in_range(secs@ + nsecs@.div_euclid(1_000_000_000))))]
    #[cfg_attr(creusot, ensures(spec::process_nanos(result) == secs@ * 1_000_000_000 + nsecs@))]
    pub fn new(secs: i64, nsecs: i64) -> ProcessCreateTime {
        ProcessCreateTime {
            secs: secs + nsecs.div_euclid(1_000_000_000),
            nsecs: nsecs.rem_euclid(1_000_000_000),
        }
    }
}
