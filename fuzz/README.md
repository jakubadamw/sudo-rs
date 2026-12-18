# Fuzzing the sudoers parser

This directory is a standalone [`cargo fuzz`](https://github.com/rust-fuzz/cargo-fuzz) crate. It
is its own workspace, so the main build does not see it.

The parser is private to the `sudo-rs` crate. `cargo fuzz` builds every crate with
`--cfg fuzzing`, which compiles the entry points in `src/sudoers/fuzzing.rs` and re-exports them
as `sudo_rs::sudoers_fuzzing`. Normal builds do not contain them.

## Targets

- `sudoers_parse` feeds arbitrary input (when it is valid UTF-8) to the top-level sudoers parser,
  `parse_lines::<Sudo>`, and to the analysis that `Sudoers::read` runs on its result (alias
  resolution and cycle detection). `@include` and `@includedir` are dropped before the analysis,
  so the fuzzer does not read files from the machine. It looks for panics, arithmetic overflows
  and hangs.
- `parse_contract` checks the LL(1) contract documented in `src/sudoers/basic_parser.rs`: if
  `Parse::parse` returns `Err(Status::Reject)`, it has not consumed any input. The first byte of
  the input selects one of the parsers in `PARSERS` in `src/sudoers/fuzzing.rs`.
- `token_length` checks that every token that the tokeniser accepts stays within the `MAX_LEN` of
  its `Token` implementation, measured in bytes. The first byte of the input selects one of the
  token types in `TOKENISERS`.

## Running

`cargo fuzz` needs a nightly toolchain. sudo-rs only builds on Linux and FreeBSD; on other hosts,
use the Docker image in this directory. From the root of the repository:

```sh
python3 fuzz/seed_corpus.py
docker build -t sudo-rs-fuzz fuzz
docker run --rm -it -v "$PWD":/src -w /src/fuzz sudo-rs-fuzz \
    cargo fuzz run -s none -a sudoers_parse -- -max_total_time=900 -timeout=10 -max_len=8192
```

Replace `sudoers_parse` with `parse_contract` or `token_length` for the other targets. On Linux,
run the `cargo fuzz` command directly from `fuzz/`.

- `seed_corpus.py` builds the seed corpora in `corpus/` from the sudoers snippets in the unit
  tests, the compliance tests and `docs/sudoers.example`.
- `-s none` turns off AddressSanitizer: the `sudoers` module forbids unsafe code, and the fuzzer
  runs several times faster without it.
- `-a` turns on debug assertions and overflow checks, which `cargo fuzz` leaves off in release
  builds.

To reproduce a crash, pass the artefact to the target:

```sh
cargo fuzz run -s none -a parse_contract artifacts/parse_contract/crash-...
```
