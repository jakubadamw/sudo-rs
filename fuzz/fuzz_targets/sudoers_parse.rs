//! Feeds arbitrary input to the top-level sudoers parser and the analysis that follows it.
//!
//! This looks for panics, arithmetic overflows (debug assertions are enabled by `cargo fuzz`)
//! and hangs (run with `-timeout=`).

#![no_main]

use libfuzzer_sys::fuzz_target;
use sudo_rs::sudoers_fuzzing::parse_sudoers;

fuzz_target!(|data: &[u8]| {
    // `Sudoers::read` rejects input that is not valid UTF-8 before it reaches the parser.
    if let Ok(text) = std::str::from_utf8(data) {
        parse_sudoers(text);
    }
});
