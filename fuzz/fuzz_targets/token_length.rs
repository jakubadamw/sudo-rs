//! Checks that every token the tokeniser in `src/sudoers/basic_parser.rs` accepts stays within
//! the `MAX_LEN` of its `Token` implementation.
//!
//! The first byte of the input selects the token type; the rest is the text it tokenises.
//! The limit is checked in bytes, which is what `Token::parse` compares against `MAX_LEN`.

#![no_main]

use libfuzzer_sys::fuzz_target;
use sudo_rs::sudoers_fuzzing::TOKENISERS;

fuzz_target!(|data: &[u8]| {
    let Some((&selector, rest)) = data.split_first() else {
        return;
    };
    let Ok(text) = std::str::from_utf8(rest) else {
        return;
    };

    let (name, tokenise) = TOKENISERS[usize::from(selector) % TOKENISERS.len()];
    if let Some(token) = tokenise(text) {
        assert!(
            token.text.len() <= token.max_len,
            "{name} token of {} bytes ({} characters) exceeds MAX_LEN = {}",
            token.text.len(),
            token.text.chars().count(),
            token.max_len,
        );
    }
});
