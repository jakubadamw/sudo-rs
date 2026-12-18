//! Checks the LL(1) contract documented in `src/sudoers/basic_parser.rs`: if `Parse::parse`
//! returns `Err(Status::Reject)`, then it has not consumed any input.
//!
//! The first byte of the input selects the parser; the rest is the text it parses.

#![no_main]

use libfuzzer_sys::fuzz_target;
use sudo_rs::sudoers_fuzzing::{Outcome, PARSERS};

fuzz_target!(|data: &[u8]| {
    let Some((&selector, rest)) = data.split_first() else {
        return;
    };
    let Ok(text) = std::str::from_utf8(rest) else {
        return;
    };

    let (name, parse) = PARSERS[usize::from(selector) % PARSERS.len()];
    let observation = parse(text);

    if observation.outcome == Outcome::Rejected {
        assert_eq!(
            (observation.position_before, &observation.remaining_before),
            (observation.position_after, &observation.remaining_after),
            "{name}::parse rejected {text:?} after consuming input",
        );
    }
});
