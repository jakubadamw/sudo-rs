//! A harness to verify `src/sudoers/matching/` of sudo-rs with Creusot.
//!
//! The module structure mirrors that of sudo-rs, so that the verified module compiles unchanged.

// Creusot's specifications of `HashMap` mention its (unstable) allocator parameter.
#![feature(allocator_ext)]
// The verified items are used by sudo-rs, not by this crate.
#![allow(dead_code)]
// The specifications of `sanitize_alias_table` need deeper macro expansion than the default.
#![recursion_limit = "256"]

mod common {
    // The values do not matter for the proofs, only the names do.
    pub const HARDENED_ENUM_VALUE_0: u32 = 0x52a2925;
    pub const HARDENED_ENUM_VALUE_1: u32 = 0xad5d6da;
    pub const HARDENED_ENUM_VALUE_2: u32 = 0x69d61fc8;
}

#[path = "../../../src/sudoers/matching/mod.rs"]
pub mod matching;

#[path = "../../../src/sudo/env/wildcard_match.rs"]
pub mod wildcard_match;

#[path = "../../../src/system/time/arith.rs"]
pub mod time_arith;

#[path = "../../../src/exec/use_pty/pipe/ring_buffer.rs"]
pub mod ring_buffer;
