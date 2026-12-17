#[cfg(creusot)]
#[path = "wildcard_match_spec.rs"]
mod spec;

#[cfg(creusot)]
use creusot_std::prelude::*;

/// Match a  test input with a pattern
/// Only wildcard characters (*) in the pattern string have a special meaning: they match on zero or more characters
// The result is proven to agree with `spec::matches`; see `proofs/README.md`.
#[cfg_attr(creusot, check(terminates))]
#[cfg_attr(creusot, ensures(result == spec::matches(test@, pattern@)))]
pub(super) fn wildcard_match(test: &[u8], pattern: &[u8]) -> bool {
    let mut test_index = 0;
    let mut pattern_index = 0;
    let mut last_star: Option<(usize, usize)> = None;

    #[cfg_attr(creusot, invariant(
        test_index@ <= test@.len() && pattern_index@ <= pattern@.len()
    ))]
    // `last_star` is where to continue after a mismatch: one byte further in the test input, and
    // just after the last `*` in the pattern.
    #[cfg_attr(creusot, invariant(match last_star {
        None => spec::matches(test@, pattern@)
            == spec::matches_from(test@, pattern@, test_index@, pattern_index@),
        Some((ts, ps)) =>
            spec::star_state(test@, pattern@, ts@, ps@, test_index@, pattern_index@)
                && spec::matches(test@, pattern@) == exists<k> ts@ <= k && k <= test@.len()
                    && spec::matches_from(test@, pattern@, k, ps@),
    }))]
    // Invoking this lemma makes it available to the provers when proving the loop body.
    #[cfg_attr(creusot, invariant(match last_star {
        None => spec::wildcard_step(test@, pattern@, 0, 0, test_index@, pattern_index@),
        Some((ts, ps)) =>
            spec::wildcard_step(test@, pattern@, ts@, ps@, test_index@, pattern_index@),
    } == ()))]
    // Every iteration either moves forward in the pattern or the test input, or moves the last
    // position to continue from after a mismatch one byte further in the test input.
    #[cfg_attr(creusot, variant(
        (test@.len() + 1 - match last_star { None => 0, Some((ts, _)) => ts@ })
            * (test@.len() + pattern@.len() + 2)
            + (test@.len() - test_index@) + (pattern@.len() - pattern_index@)
    ))]
    loop {
        match (pattern.get(pattern_index), test.get(test_index)) {
            (Some(p), Some(t)) => {
                if *p == b'*' {
                    pattern_index += 1;
                    last_star = Some((test_index, pattern_index));
                } else if *p == *t {
                    pattern_index += 1;
                    test_index += 1;
                } else if let Some((t_index, p_index)) = last_star {
                    test_index = t_index + 1;
                    pattern_index = p_index;
                    last_star = Some((test_index, pattern_index));
                } else {
                    return false;
                }
            }
            (None, Some(_)) => {
                if let Some((t_index, p_index)) = last_star {
                    test_index = t_index + 1;
                    pattern_index = p_index;
                    last_star = Some((test_index, pattern_index));
                } else {
                    return false;
                }
            }
            (Some(b'*'), None) => {
                pattern_index += 1;
            }
            (None, None) => {
                return true;
            }
            _ => {
                return false;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::wildcard_match;

    #[test]
    fn test_wildcard_match() {
        let tests = vec![
            ("foo bar", "foo *", true),
            ("foo bar", "foo ba*", true),
            ("foo bar", "foo *ar", true),
            ("foo bar", "foo *r", true),
            ("foo bar", "foo *ab", false),
            ("foo bar", "foo r*", false),
            ("foo bar", "*oo bar", true),
            ("foo bar", "*f* bar", true),
            ("foo bar", "*f bar", false),
            ("foo ", "foo *", true),
            ("foo", "foo *", false),
            ("foo", "foo*", true),
            ("foo bar", "f*******r", true),
            ("foo******bar", "f*r", true),
            ("foo********bar", "foo bar", false),
            ("#%^$V@#TYH%&rot13%#@$%#$%", "#%^$V@#*t13%#@$%#$%", true),
            ("#%^$V@#TYH%&rot13%#@$%#$%", "*%^*%&rot*%#$%", true),
            ("#%^$V@#TYH%&rot13%#@$%#$%", "#%^$V@#TYH%&r*%#@$#$%", false),
            ("#%^$V@#TYH%&rot13%#@$%#$%", "#%^$V@#*******@$%#$%", true),
        ];

        for (test, pattern, expected) in tests.into_iter() {
            assert_eq!(
                wildcard_match(test.as_bytes(), pattern.as_bytes()),
                expected,
                "\"{}\" {} match {}",
                test,
                if expected { "should" } else { "should not" },
                pattern
            );
        }
    }
}
