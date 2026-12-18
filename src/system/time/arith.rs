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

    /// Like [`SystemTime::new`], but returns `None` if the seconds do not fit in an `i64`.
    #[cfg_attr(creusot, ensures(match result {
        Some(time) => spec::nanos(time) == secs@ * 1_000_000_000 + nsecs@,
        None => !spec::in_range(secs@ + nsecs@.div_euclid(1_000_000_000)),
    }))]
    pub(crate) fn checked_new(secs: i64, nsecs: i64) -> Option<SystemTime> {
        Some(SystemTime {
            secs: secs.checked_add(nsecs.div_euclid(1_000_000_000))?,
            nsecs: nsecs.rem_euclid(1_000_000_000),
        })
    }

    /// The sum, or `None` if its seconds (or those of `rhs`) do not fit in an `i64`.
    #[cfg_attr(creusot, ensures(match result {
        Some(sum) => spec::nanos(sum) == spec::nanos(self) + rhs@
            && rhs@ / 1_000_000_000 <= i64::MAX@,
        None => rhs@ / 1_000_000_000 > i64::MAX@
            || !spec::in_range((spec::nanos(self) + rhs@).div_euclid(1_000_000_000)),
    }))]
    #[inline]
    fn checked_add(self, rhs: Duration) -> Option<SystemTime> {
        let rhs_secs = rhs.as_secs().try_into().ok()?;
        let rhs_nsecs = rhs.subsec_nanos().into();

        let secs = self.secs.checked_add(rhs_secs)?;
        let nsecs = self.nsecs.checked_add(rhs_nsecs)?;

        SystemTime::checked_new(secs, nsecs)
    }

    /// The difference, or `None` if its seconds (or those of `rhs`) do not fit in an `i64`.
    #[cfg_attr(creusot, ensures(match result {
        Some(difference) => spec::nanos(difference) == spec::nanos(self) - rhs@
            && rhs@ / 1_000_000_000 <= i64::MAX@,
        None => rhs@ / 1_000_000_000 > i64::MAX@
            || !spec::in_range((spec::nanos(self) - rhs@).div_euclid(1_000_000_000)),
    }))]
    #[inline]
    fn checked_sub(self, rhs: Duration) -> Option<SystemTime> {
        let rhs_secs = rhs.as_secs().try_into().ok()?;
        let rhs_nsecs = rhs.subsec_nanos().into();

        let secs = self.secs.checked_sub(rhs_secs)?;
        let nsecs = self.nsecs.checked_sub(rhs_nsecs)?;

        SystemTime::checked_new(secs, nsecs)
    }

    /// The difference, or the earliest time that can be represented if it does not fit.
    #[cfg_attr(creusot, ensures(if rhs@ / 1_000_000_000 <= i64::MAX@
        && spec::in_range((spec::nanos(self) - rhs@).div_euclid(1_000_000_000))
    {
        spec::nanos(result) == spec::nanos(self) - rhs@
    } else {
        result.secs == i64::MIN && result.nsecs == 0i64
    }))]
    pub(crate) fn saturating_sub(self, rhs: Duration) -> SystemTime {
        self.checked_sub(rhs).unwrap_or(SystemTime {
            secs: i64::MIN,
            nsecs: 0,
        })
    }
}

impl Add<Duration> for SystemTime {
    type Output = SystemTime;

    #[cfg_attr(creusot, requires(rhs@ / 1_000_000_000 <= i64::MAX@
        && spec::in_range((spec::nanos(self) + rhs@).div_euclid(1_000_000_000))))]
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
        && spec::in_range((spec::nanos(self) - rhs@).div_euclid(1_000_000_000))))]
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

    /// Like [`ProcessCreateTime::new`], but returns `None` if the seconds do not fit in an `i64`.
    #[cfg_attr(creusot, ensures(match result {
        Some(time) => spec::process_nanos(time) == secs@ * 1_000_000_000 + nsecs@,
        None => !spec::in_range(secs@ + nsecs@.div_euclid(1_000_000_000)),
    }))]
    pub(crate) fn checked_new(secs: i64, nsecs: i64) -> Option<ProcessCreateTime> {
        Some(ProcessCreateTime {
            secs: secs.checked_add(nsecs.div_euclid(1_000_000_000))?,
            nsecs: nsecs.rem_euclid(1_000_000_000),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_new_rejects_seconds_that_do_not_fit() {
        assert_eq!(SystemTime::checked_new(i64::MAX, 1_000_000_000), None);
        assert_eq!(SystemTime::checked_new(i64::MIN, -1), None);
        assert_eq!(
            SystemTime::checked_new(-1, 2_000_000_000),
            Some(SystemTime::new(1, 0))
        );
        assert_eq!(
            ProcessCreateTime::checked_new(i64::MAX, 1_000_000_000),
            None
        );
        assert_eq!(
            ProcessCreateTime::checked_new(2, -500_000_000),
            Some(ProcessCreateTime::new(1, 500_000_000))
        );
    }

    #[test]
    fn checked_arithmetic_does_not_overflow_when_nanoseconds_carry() {
        // The seconds add up to exactly `i64::MAX`, and the nanoseconds carry.
        let time = SystemTime::new(i64::MAX - 1, 500_000_000);
        assert_eq!(time.checked_add(Duration::from_millis(1_600)), None);
        // The seconds subtract to exactly `i64::MIN`, and the nanoseconds borrow.
        let time = SystemTime::new(i64::MIN + 1, 500_000_000);
        assert_eq!(time.checked_sub(Duration::from_millis(1_600)), None);
    }

    #[test]
    fn saturating_sub() {
        let time = SystemTime::new(10, 0);
        assert_eq!(
            time.saturating_sub(Duration::from_secs(4)),
            SystemTime::new(6, 0)
        );
        assert_eq!(
            time.saturating_sub(Duration::from_secs(u64::MAX)),
            SystemTime::new(i64::MIN, 0)
        );
    }
}
