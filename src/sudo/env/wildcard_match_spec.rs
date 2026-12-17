//! Creusot specification of `wildcard_match`.
//!
//! This module is only compiled when verifying sudo-rs with Creusot (i.e. under `cfg(creusot)`);
//! it has no effect on normal builds. See `proofs/README.md`.

use creusot_std::{logic::such_that, prelude::*};

/// The wildcard character.
#[logic(open(super))]
pub(super) fn star() -> u8 {
    42u8
}

/// `test[i..]` matches `pattern[j..]`, where every `*` in the pattern matches any sequence of
/// bytes, and every other byte matches itself.
#[logic(open(super))]
#[requires(0 <= i && i <= test.len() && 0 <= j && j <= pattern.len())]
#[variant((test.len() - i) + (pattern.len() - j))]
pub(super) fn matches_from(test: Seq<u8>, pattern: Seq<u8>, i: Int, j: Int) -> bool {
    pearlite! {
        if j == pattern.len() {
            i == test.len()
        } else if pattern[j] == star() {
            matches_from(test, pattern, i, j + 1)
                || (i < test.len() && matches_from(test, pattern, i + 1, j))
        } else {
            i < test.len() && test[i] == pattern[j] && matches_from(test, pattern, i + 1, j + 1)
        }
    }
}

/// `test` matches `pattern`.
#[logic(open(super))]
pub(super) fn matches(test: Seq<u8>, pattern: Seq<u8>) -> bool {
    matches_from(test, pattern, 0, 0)
}

/// The number of bytes in `pattern[a..b]` that are not `*`.
#[logic(open(super))]
#[requires(0 <= a && a <= b && b <= pattern.len())]
#[variant(b - a)]
pub(super) fn literals(pattern: Seq<u8>, a: Int, b: Int) -> Int {
    pearlite! {
        if a == b { 0 }
        else { literals(pattern, a, b - 1) + if pattern[b - 1] == star() { 0 } else { 1 } }
    }
}

/// [`literals`] is additive.
#[logic]
#[requires(0 <= a && a <= b && b <= c && c <= pattern.len())]
#[ensures(literals(pattern, a, c) == literals(pattern, a, b) + literals(pattern, b, c))]
#[ensures(literals(pattern, b, c) >= 0)]
#[variant(c - b)]
pub(super) fn literals_split(pattern: Seq<u8>, a: Int, b: Int, c: Int) {
    if b < c {
        literals_split(pattern, a, b, c - 1)
    }
}

/// A `*` matches any number of bytes.
#[logic]
#[requires(0 <= i && i <= test.len() && 0 <= j && j < pattern.len())]
#[requires(pattern[j] == star())]
#[ensures(matches_from(test, pattern, i, j)
    == exists<k> i <= k && k <= test.len() && matches_from(test, pattern, k, j + 1))]
#[variant(test.len() - i)]
pub(super) fn star_lemma(test: Seq<u8>, pattern: Seq<u8>, i: Int, j: Int) {
    if i < test.len() {
        star_lemma(test, pattern, i + 1, j)
    }
}

/// A sequence of literal bytes in the pattern matches exactly those bytes.
#[logic]
#[requires(0 <= a && a <= b && b <= pattern.len())]
#[requires(forall<q> a <= q && q < b ==> pattern[q] != star())]
#[ensures(forall<k> 0 <= k && k <= test.len() ==> matches_from(test, pattern, k, a)
    == (k + (b - a) <= test.len()
        && (forall<q> 0 <= q && q < b - a ==> test[k + q] == pattern[a + q])
        && matches_from(test, pattern, k + (b - a), b)))]
#[variant(b - a)]
pub(super) fn literal_lemma(test: Seq<u8>, pattern: Seq<u8>, a: Int, b: Int) {
    if a < b {
        literal_lemma(test, pattern, a + 1, b)
    }
}

/// A match needs at least as many bytes as the pattern has literal bytes.
#[logic]
#[requires(0 <= k && k <= test.len() && 0 <= q && q <= pattern.len())]
#[ensures(matches_from(test, pattern, k, q) ==> test.len() - k >= literals(pattern, q, pattern.len()))]
#[variant((test.len() - k) + (pattern.len() - q))]
pub(super) fn length_lemma(test: Seq<u8>, pattern: Seq<u8>, k: Int, q: Int) {
    if q < pattern.len() {
        literals_split(pattern, q, q + 1, pattern.len());
        length_lemma(test, pattern, k, q + 1);
        if k < test.len() {
            length_lemma(test, pattern, k + 1, q);
            length_lemma(test, pattern, k + 1, q + 1);
        }
    }
}

/// When the algorithm meets a `*` after a sequence of literal bytes that matched, it can forget
/// the previous `*`: if the pattern matches from any position at or after `ts`, it matches from
/// after the earliest match of the literal bytes.
#[logic]
#[requires(0 <= ts && ts <= ti && ti <= test.len())]
#[requires(0 <= ps && ps <= pi && pi < pattern.len() && pattern[pi] == star())]
#[requires(ti - ts == pi - ps)]
#[requires(forall<q> ps <= q && q < pi ==> pattern[q] != star())]
#[requires(forall<q> 0 <= q && q < pi - ps ==> test[ts + q] == pattern[ps + q])]
#[ensures((exists<k> ts <= k && k <= test.len() && matches_from(test, pattern, k, ps))
    == (exists<m> ti <= m && m <= test.len() && matches_from(test, pattern, m, pi + 1)))]
pub(super) fn earliest_lemma(test: Seq<u8>, pattern: Seq<u8>, ts: Int, ti: Int, ps: Int, pi: Int) {
    pearlite! {
        literal_lemma(test, pattern, ps, pi);
        star_lemma(test, pattern, ti, pi);
        if exists<k> ts <= k && k <= test.len() && matches_from(test, pattern, k, ps) {
            let k = such_that(|k| ts <= k && k <= test.len() && matches_from(test, pattern, k, ps));
            star_lemma(test, pattern, k + (pi - ps), pi);
        }
    }
}

/// The state of `wildcard_match` after it met a `*` just before `pattern[ps]`, and then started
/// to match `pattern[ps..pi]` with `test[ts..ti]`.
#[logic(open(super))]
pub(super) fn star_state(
    test: Seq<u8>,
    pattern: Seq<u8>,
    ts: Int,
    ps: Int,
    ti: Int,
    pi: Int,
) -> bool {
    pearlite! {
        1 <= ps && ps <= pi && pi <= pattern.len() && pattern[ps - 1] == star()
            && 0 <= ts && ts <= ti && ti <= test.len()
            && matches_from(test, pattern, ts, ps) == matches_from(test, pattern, ti, pi)
            && ti - ts == literals(pattern, ps, pi)
            && (ti < test.len() ==>
                (forall<q> ps <= q && q < pi ==> pattern[q] != star())
                    && forall<q> 0 <= q && q < pi - ps ==> test[ts + q] == pattern[ps + q])
    }
}

/// Without `*`, [`literals`] counts all bytes.
#[logic]
#[requires(0 <= a && a <= b && b <= pattern.len())]
#[requires(forall<q> a <= q && q < b ==> pattern[q] != star())]
#[ensures(literals(pattern, a, b) == b - a)]
#[variant(b - a)]
pub(super) fn literals_all(pattern: Seq<u8>, a: Int, b: Int) {
    if a < b {
        literals_all(pattern, a, b - 1)
    }
}

/// The facts about matching at `test[ti..]` and `pattern[pi..]` that one iteration of the loop in
/// `wildcard_match` needs, given the last `*` it met (see [`star_state`]).
#[logic]
#[requires(0 <= ti && ti <= test.len() && 0 <= pi && pi <= pattern.len())]
#[ensures(star_state(test, pattern, ts, ps, ti, pi) && ti < test.len() ==> ti - ts == pi - ps)]
#[ensures(pi < pattern.len() && pattern[pi] == star() ==> matches_from(test, pattern, ti, pi)
    == exists<k> ti <= k && k <= test.len() && matches_from(test, pattern, k, pi + 1))]
#[ensures(star_state(test, pattern, ts, ps, ti, pi)
    && ti < test.len() && pi < pattern.len() && pattern[pi] == star()
    ==> (exists<k> ts <= k && k <= test.len() && matches_from(test, pattern, k, ps))
        == (exists<m> ti <= m && m <= test.len() && matches_from(test, pattern, m, pi + 1)))]
#[ensures(star_state(test, pattern, ts, ps, ti, pi)
    && ti == test.len() && pi < pattern.len() && pattern[pi] != star()
    ==> !(exists<k> ts <= k && k <= test.len() && matches_from(test, pattern, k, ps)))]
pub(super) fn wildcard_step(test: Seq<u8>, pattern: Seq<u8>, ts: Int, ps: Int, ti: Int, pi: Int) {
    pearlite! {
        if star_state(test, pattern, ts, ps, ti, pi) && ti < test.len() {
            literals_all(pattern, ps, pi);
        }
        if pi < pattern.len() && pattern[pi] == star() {
            star_lemma(test, pattern, ti, pi);
            if star_state(test, pattern, ts, ps, ti, pi) && ti < test.len() {
                earliest_lemma(test, pattern, ts, ti, ps, pi);
            }
        }
        if star_state(test, pattern, ts, ps, ti, pi)
            && ti == test.len() && pi < pattern.len() && pattern[pi] != star()
        {
            literals_split(pattern, ps, pi, pattern.len());
            literals_split(pattern, pi, pi + 1, pattern.len());
            if exists<k> ts <= k && k <= test.len() && matches_from(test, pattern, k, ps) {
                let k = such_that(|k| ts <= k && k <= test.len()
                    && matches_from(test, pattern, k, ps));
                length_lemma(test, pattern, k, ps);
            }
        }
    }
}
