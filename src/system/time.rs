use std::{
    io::{Read, Write},
    mem::MaybeUninit,
};

mod arith;

pub use arith::{ProcessCreateTime, SystemTime};

/// The error for a stored timestamp that cannot be represented.
fn out_of_range() -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, "timestamp out of range")
}

impl SystemTime {
    pub fn now() -> std::io::Result<SystemTime> {
        let mut spec = MaybeUninit::<libc::timespec>::uninit();
        // SAFETY: valid pointer is passed to clock_gettime
        crate::cutils::cerr(unsafe {
            libc::clock_gettime(libc::CLOCK_BOOTTIME, spec.as_mut_ptr())
        })?;
        // SAFETY: The `libc::clock_gettime` will correctly initialize `spec`,
        // otherwise it will return early with the `?` operator.
        let spec = unsafe { spec.assume_init() };
        Ok(spec.into())
    }

    pub(super) fn encode(&self, target: &mut impl Write) -> std::io::Result<()> {
        let secs = self.secs.to_ne_bytes();
        let nsecs = self.nsecs.to_ne_bytes();
        target.write_all(&secs)?;
        target.write_all(&nsecs)?;
        Ok(())
    }

    pub(super) fn decode(from: &mut impl Read) -> std::io::Result<SystemTime> {
        let mut sec_bytes = [0; 8];
        let mut nsec_bytes = [0; 8];

        from.read_exact(&mut sec_bytes)?;
        from.read_exact(&mut nsec_bytes)?;

        SystemTime::checked_new(
            i64::from_ne_bytes(sec_bytes),
            i64::from_ne_bytes(nsec_bytes),
        )
        .ok_or_else(out_of_range)
    }
}

impl From<libc::timespec> for SystemTime {
    #[allow(clippy::useless_conversion)]
    fn from(value: libc::timespec) -> Self {
        SystemTime::new(value.tv_sec.into(), value.tv_nsec.into())
    }
}

impl ProcessCreateTime {
    /// The current time on the same clock `Process::starting_time` reports.
    ///
    /// This deliberately does NOT reuse `SystemTime::now`, which always reads
    /// `CLOCK_BOOTTIME`. On FreeBSD the process start time comes from
    /// `kinfo_proc.ki_start`, which the kernel exports as absolute wall clock,
    /// while `CLOCK_BOOTTIME` is an alias for the uptime clock there -- so the
    /// two are not comparable. `SystemTime::now` must stay on the monotonic
    /// clock (it guards the credential cache timeout), hence the split.
    #[cfg(test)]
    pub(super) fn now() -> std::io::Result<ProcessCreateTime> {
        let mut spec = MaybeUninit::<libc::timespec>::uninit();
        // SAFETY: valid pointer is passed to clock_gettime
        crate::cutils::cerr(unsafe {
            libc::clock_gettime(
                if cfg!(target_os = "freebsd") {
                    libc::CLOCK_REALTIME
                } else {
                    libc::CLOCK_BOOTTIME
                },
                spec.as_mut_ptr(),
            )
        })?;
        // SAFETY: The `libc::clock_gettime` will correctly initialize `spec`,
        // otherwise it will return early with the `?` operator.
        let spec = unsafe { spec.assume_init() };

        // the below conversion is not as useless as clippy thinks, on 32bit systems
        #[allow(clippy::useless_conversion)]
        Ok(ProcessCreateTime::new(
            spec.tv_sec.into(),
            spec.tv_nsec.into(),
        ))
    }

    pub(super) fn encode(&self, target: &mut impl Write) -> std::io::Result<()> {
        let secs = self.secs.to_ne_bytes();
        let nsecs = self.nsecs.to_ne_bytes();
        target.write_all(&secs)?;
        target.write_all(&nsecs)?;
        Ok(())
    }

    pub(super) fn decode(from: &mut impl Read) -> std::io::Result<ProcessCreateTime> {
        let mut sec_bytes = [0; 8];
        let mut nsec_bytes = [0; 8];

        from.read_exact(&mut sec_bytes)?;
        from.read_exact(&mut nsec_bytes)?;

        ProcessCreateTime::checked_new(
            i64::from_ne_bytes(sec_bytes),
            i64::from_ne_bytes(nsec_bytes),
        )
        .ok_or_else(out_of_range)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn test_new_system_time() {
        assert_eq!(SystemTime::new(-1, 2_000_000_000), SystemTime::new(1, 0));
        assert_eq!(
            SystemTime::new(2, -500_000_000),
            SystemTime::new(1, 500_000_000)
        );
    }

    #[test]
    fn decoding_rejects_timestamps_out_of_range() {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&i64::MAX.to_ne_bytes());
        bytes.extend_from_slice(&1_000_000_000i64.to_ne_bytes());
        let error = SystemTime::decode(&mut &bytes[..]).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
        let error = ProcessCreateTime::decode(&mut &bytes[..]).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
    }

    #[test]
    fn test_time_ops() {
        assert_eq!(
            SystemTime::new(0, 0) + Duration::from_secs(3),
            SystemTime::new(3, 0)
        );
        assert_eq!(
            SystemTime::new(0, 500_000_000) + Duration::from_nanos(2_500_000_000),
            SystemTime::new(3, 0)
        );
        assert_eq!(
            SystemTime::new(10, 0) - Duration::from_secs(4),
            SystemTime::new(6, 0)
        );
        assert_eq!(
            SystemTime::new(10, 0) - Duration::from_nanos(3_500_000_000),
            SystemTime::new(6, 500_000_000)
        );
    }

    #[test]
    fn get_process_start_time() {
        use crate::system::{Process, WithProcess};
        let time = Process::starting_time(WithProcess::Current).unwrap();

        let now = super::ProcessCreateTime::now().unwrap();

        assert!(time.secs > now.secs - 24 * 60 * 60);
        assert!(time < now);
    }
}
