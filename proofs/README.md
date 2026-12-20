# Formal proofs of the sudoers policy logic

This directory contains two proofs of the core of the sudoers policy decision: how a list of
(possibly negated, possibly aliased) items is matched, where the last match wins, and how alias
membership is computed.

- `sudoers.mlw` is the original, hand-written WhyML model of this logic, checked with Why3. It is
  not linked to the Rust code. It is kept as a reference.
- `creusot/` verifies the **actual Rust code** in `src/sudoers/matching/` with
  [Creusot](https://github.com/creusot-rs/creusot), using the same specifications as
  `sudoers.mlw`. Creusot translates Rust to Why3, so the prover back end (Why3 and SMT solvers) is
  the same as for `sudoers.mlw`.

## What is proved

| `sudoers.mlw` | Creusot (`src/sudoers/matching/`) | Status |
| --- | --- | --- |
| `FindItem.find_item` and its postcondition | `find_item`, with `spec::find_item_post` | Proved |
| `AliasTable.get_aliases` and its postconditions | `get_aliases`, with `spec::alias_recorded` | Proved |
| `prepending_doesnt_change_match`, `final_match_exists` | `spec::prepend_all_lemma`, `spec::final_match_exists` and others | Proved |
| `Expansion.expand_aliases`, `Expansion.expand_all_aliases` | `expansion::expand_once`, `expansion::expand_all` and their lemmas | Proved |
| `Correctness.demonstration` | `expansion::expansion_correctness` and `expansion::demonstration` | Proved |
| `WeakPermut` | — | Not needed (see below) |
| — | `wildcard_match` (`src/sudo/env/wildcard_match.rs`) | Proved |
| — | `sanitize_alias_table` | Proved |
| — | `SystemTime` and `ProcessCreateTime` arithmetic (`src/system/time/arith.rs`) | Proved |
| — | The ring buffer of the pseudo-terminal relay (`src/exec/use_pty/pipe/ring_buffer.rs`) | Proved |

In words:

- **`find_item`**: if it returns `Some(info)`, then some item matched, and the *last* matching
  item allows access (taking the alias table into account: a matched alias that maps to `false`
  flips the judgement). If it returns `None`, then either no item matched, or the last matching
  item denies access. This holds for any iterator with a Creusot specification, and for any
  predicate closure that is total and deterministic.
- **`get_aliases`**: for every alias definition, the resulting table contains the alias if and only
  if some item in its definition matches, and it maps the alias to `true` if and only if the last
  matching item in its definition allows access. Like in `sudoers.mlw`, this assumes that alias
  names are unique and that the definitions are topologically sorted (see the assumptions below).
  The table contains no other aliases.
- **The alias handling is correct** (`src/sudoers/matching/expansion.rs`): deciding with
  `find_item` and the table computed by `get_aliases` gives the same result as deciding on the
  items with every alias expanded, i.e. replaced by its definition (negated, for a negated alias)
  until no aliases remain, at which point no alias table is needed. sudo-rs never expands
  aliases: the expansion is only defined in the specification, as a reference semantics.
  `expansion::demonstration` calls the real `get_aliases` and `find_item`, and proves that their
  result equals that of the expansion.

  This differs from `sudoers.mlw` in two ways:
  - **Undefined aliases are allowed.** `sudoers.mlw` requires all aliases to be defined. But
    `sanitize_alias_table` only reports undefined aliases, and `sudo` then uses the policy anyway.
    An undefined alias never matches, and it expands to nothing, so the theorem still holds.
    This needs one more round of expansion (the number of definitions plus one).
  - **There is no `WeakPermut`.** In `sudoers.mlw`, the expansion looks definitions up in the
    table in any order, and `get_aliases` processes them in a topologically sorted order, so it
    needs lemmas about permutations. Here, both use the same order (`spec::ordered`): alias names
    are unique, so the order in which definitions are looked up does not matter.

Beyond `sudoers.mlw`:

- **`wildcard_match`** (`src/sudo/env/wildcard_match.rs`), which matches environment variables
  against the `env_keep` and `env_check` patterns: it returns `true` exactly when the pattern
  matches, where `*` matches any sequence of bytes and every other byte matches itself
  (`spec::matches`), and it always terminates. Its logic is in `wildcard_match_spec.rs`.
- **`sanitize_alias_table`**, which orders the alias definitions before `get_aliases` uses them:
  every index in the result is in bounds, and the definitions it selects have unique names. If it
  reports no problems (no duplicate, undefined or recursive aliases), the order is also
  topologically sorted. So for files without such problems, the preconditions of `get_aliases`
  and of the correctness theorem are proven rather than assumed. (Without the condition, the
  order would not be topologically sorted for cyclic aliases: `sanitize_alias_table` reports them,
  but still includes them, and `sudo` then uses the policy anyway.)
- **The arithmetic of timestamps** (`src/system/time/arith.rs`), which the credential cache uses
  to check whether a record has expired: `SystemTime::new` and `ProcessCreateTime::new`
  normalise their nanoseconds to less than a second (a type invariant) without changing the
  instant, and their `checked_new` variants return `None` when the seconds do not fit in an `i64`;
  `checked_add` and `checked_sub` compute the exact sum or difference with a `Duration`, and
  return `None` exactly when its seconds (or those of the `Duration`) do not fit in an `i64`;
  `saturating_sub` returns the exact difference when it fits, and the earliest time that can be
  represented otherwise; `+` and `-` do not panic when the result fits.
- **The ring buffer** (`src/exec/use_pty/pipe/ring_buffer.rs`), which stores the bytes that the
  pseudo-terminal relay has read but not yet written: its indices stay in bounds (a type
  invariant: `start < LEN` and `len <= LEN`), so it never panics or overflows, and its
  `debug_assert!`s hold. Its contents are modelled as a sequence of bytes, oldest first, which wraps
  around the end of the storage. Readers and writers are given a logical history: the bytes that
  a reader has produced, or that a writer has consumed, so far. `insert` keeps the bytes already
  in the buffer and appends the bytes that it read, exactly as they were appended to the reader's
  history; `remove` removes bytes from the front of the buffer and they are exactly those appended
  to the writer's history; both change nothing when they fail. `new`, `is_empty` and `is_full`
  are specified too. **So bytes leave the buffer in the order in which they entered it**: the
  verified function `relay` (in `ring_buffer_spec.rs`) calls `insert` and `remove` in any order,
  and proves that what the reader has produced is always what the writer has consumed, followed by
  the contents of the buffer. This assumes that readers and writers behave as `std` documents
  (see the assumptions below).

The specifications are attached to the code as `#[cfg_attr(creusot, ...)]` attributes, and the
logical definitions and lemmas are in `src/sudoers/matching/spec.rs`, which is only compiled when
verifying. Normal builds are not affected, and do not depend on Creusot.

## How to run the proofs

1. Install Creusot **v0.16.0**, following
   [its instructions](https://github.com/creusot-rs/creusot#installing-creusot-as-a-user). This
   needs `rustup`, `opam` and about 3 GB of disk space, and takes 20–40 minutes, mostly to build
   OCaml and Why3:

   ```sh
   git clone --branch v0.16.0 https://github.com/creusot-rs/creusot
   cd creusot
   ./INSTALL
   ```

   On macOS, `opam` may ask for `autoconf`, `automake`, `expat`, `zlib` and `gtksourceview3` from
   Homebrew. Colibri2 and CVC4 are optional: the proofs only use Alt-Ergo, Z3 and CVC5.

2. Check the recorded proofs:

   ```sh
   cd proofs/creusot
   cargo creusot --replay
   ```

   To search for proofs again (for example after changing the code or the specifications), run
   `cargo creusot` instead; it records the proofs it finds in `why3find.proofs/`. To prove only some
   items, pass patterns, e.g. `cargo creusot matching::find_item`. To inspect a failing goal, add
   `-i` to open the Why3 IDE.

The CI workflow `.github/workflows/creusot.yaml` replays the proofs whenever the verified module or
the proofs change.

### Timing

On an Apple M4 Max (16 cores):

- Compiling `creusot-std` and translating the modules, then checking all proofs (89 files):
  about 24 seconds.
- Checking all proofs again (without any caches): about 11 seconds; about 33 seconds when limited
  to 2 parallel provers, as on a typical CI runner.

`why3find.json` gives each prover call up to 5 seconds (rather than Creusot's default of 1
second), so that the proofs also replay on slower or busier machines.

### Versions

| Tool | Version |
| --- | --- |
| Creusot, `creusot-std` | 0.16.0 |
| Rust toolchain (used by Creusot) | `nightly-2026-10-26` |
| Why3 | 1.8.2+git (`05bf4ddf`) |
| why3find | 1.3.0+dev (`89dd8721`) |
| Alt-Ergo | 2.6.4 |
| Z3 | 5.3.2 |
| CVC5 | 1.4.1 |

All of these except the Rust toolchain are installed by Creusot's `./INSTALL`.

## How it is set up

- `src/sudoers/matching/mod.rs` contains the verified code: the `Qualified`, `Meta`, `Def` and
  `VecOrd` types, `find_item`, the `WithInfo` trait and `get_aliases`. sudo-rs uses them through
  re-exports in `ast.rs`, `tokens.rs` and `sudoers/mod.rs`.
- `src/sudoers/matching/spec.rs` contains the logical definitions and lemmas for the
  specifications, and `src/sudoers/matching/expansion.rs` the correctness theorem. Both are only
  compiled when verifying.
- `src/sudo/env/wildcard_match.rs` is verified as it is; its specification is in
  `src/sudo/env/wildcard_match_spec.rs`, which is only compiled when verifying.
- `src/system/time/arith.rs` contains the timestamp types and their arithmetic; its
  specification is in `src/system/time/arith_spec.rs`, which is only compiled when verifying.
- `src/exec/use_pty/pipe/ring_buffer.rs` is verified as it is; its specification is in
  `ring_buffer_spec.rs` next to it, which is only compiled when verifying.
- `proofs/creusot/` is a separate crate that compiles exactly these modules (through `#[path]`
  attributes), with `creusot-std` as a dependency. So `creusot-std` (which is LGPL-licensed) appears
  neither in sudo-rs's `Cargo.toml` nor in its `Cargo.lock`. The crate is not part of a workspace
  and is excluded from the published package.
- Creusot cannot verify the whole sudo-rs crate: it requires a specification (a `DeepModel`) for
  every `PartialEq` implementation, and would need many other changes in unrelated code. Hence
  the self-contained modules.

### Changes to the Rust code

All changes keep the behaviour identical, and the existing tests pass.

1. **The verified code was moved to `src/sudoers/matching/mod.rs`** (from `sudoers/mod.rs`,
   `ast.rs` and `tokens.rs`), unchanged, and re-exported from the original modules. This lets
   Creusot compile just this code (see above). Some items became `pub(super)` as a result.
2. **`PartialEq` on `Qualified` is now only derived in tests**, like it already was for `Meta`.
   Only the tests use it, and under Creusot, a derived `PartialEq` on a generic type requires a
   specification that cannot be given for `#[repr(u32)]` enums.
3. **`find_item` has an extra bound, `Iter::IntoIter: SpecifiedIterator`.** In normal builds, every
   type implements this trait, so it has no effect. When verifying, it requires the iterator to
   have a Creusot specification, which is needed to say anything about what the loop sees.
4. **`get_aliases` iterates over `&table.0` and indexes `table.1`**, instead of calling
   `VecOrd::iter`. This is `VecOrd::iter` inlined. Creusot cannot attach a specification to a
   function that returns `impl Trait`, so the loop would know nothing about the items.
5. **`wildcard_match` gives `last_star` an explicit type, and compares bytes rather than
   references to them** (`*p == *t`). Creusot needs the type before it sees the loop body, and
   only knows that the comparison of bytes terminates.
6. **`get_aliases` has one ghost assertion** (`#[cfg(creusot)] proof_assert!(..)`) at the start
   of its loop body, which relates the current definition to the table. It is removed from normal
   builds, like the specifications.
7. **`sanitize_alias_table` is split in two.** The depth-first search moved, unchanged, into the
   `matching` module, where it reports problems as `AliasProblem` values rather than formatted
   messages. The original function in `sudoers/mod.rs` formats them into the same messages, in
   the same order. Creusot does not support `format!`. The search also has a few ghost
   statements (snapshots of its state, and assertions that invoke lemmas), which are removed
   from normal builds.
8. **The timestamp types and their arithmetic moved, unchanged, from `src/system/time.rs` to
   `src/system/time/arith.rs`**, so that they can be verified without the parts that use `libc`
   and I/O, which stay in `time.rs`. `SystemTime::new` is now `pub(crate)` (it was visible in
   `system`). When verifying, the comparison traits (`PartialEq`, `PartialOrd`, `Ord`) are
   derived with `creusot-std`'s equivalent derive macros, which Creusot can relate to their
   specifications; normal builds still use the standard library's.
9. **Three fixes for timestamps that do not fit in an `i64`**, which the proof revealed. None
   of them can be triggered without root privileges, and the first two only matter for values
   hundreds of billions of years away:
   - `checked_add` and `checked_sub` no longer overflow (instead of returning `None`) when the
     seconds of the result are exactly `i64::MAX` (or `i64::MIN`) and the nanoseconds carry (or
     borrow).
   - Decoding a stored timestamp whose seconds do not fit returns an `InvalidData` error, so that
     a corrupted record in the credential cache is discarded like other invalid records. Before,
     the timestamp overflowed: it wrapped around in release builds and panicked in debug builds.
   - A `timestamp_timeout` longer than `i64::MAX` seconds (which the parser accepts) no longer
     makes `sudo` panic when it checks a credential record: records then do not expire.
10. **`Cargo.toml` declares the `creusot` cfg** (in `[lints.rust]`), to avoid `unexpected_cfgs`
   warnings.
11. **The ring buffer calls `read_vectored` and `write_vectored` through two small helper
   functions**, `read_vectored` and `write_vectored` in `ring_buffer.rs`, which make the same calls
   with the same buffers. Creusot cannot follow what a reader writes through an `IoSliceMut`, so
   these helpers are trusted (see below). `insert` also stores the result of `read_vectored` in a
   variable before applying `?` in one case, for a ghost assertion (removed from normal builds)
   that the bytes already in the buffer did not change.

## Trusted assumptions

The proofs rely on the following, which are not themselves verified:

- **Specifications of the standard library.** Those provided by `creusot-std` (e.g. for `Vec`,
  slice iterators, `Once`, `Chain`, `bool::then` and closures), plus these, written for this proof
  in `src/sudoers/matching/spec.rs` (`extern_spec!`):
  - `HashMap::new`, `HashMap::contains_key`, `HashMap::insert` and indexing (`Index`), in terms of a
    finite map from the keys' deep models to the values;
  - `String::clone` returns a string with the same contents;
  - `HashSet::new` and `HashSet::insert`, in terms of a finite set of the elements' deep models;
  - `<[T]>::contains`, in terms of the elements' deep models;
  - `Iterator::position`, only for closures without precondition or side effects (as `creusot-std`
    requires for `Iterator::filter`);
  - `i64::div_euclid` and `i64::rem_euclid` (in `src/system/time/arith_spec.rs`), in terms of
    Euclidean division on integers;
  - `Read::read` and `Write::write` (in `src/exec/use_pty/pipe/ring_buffer_spec.rs`): when they
    succeed with `n`, `n` is at most the length of the buffer, and the first `n` bytes of the
    buffer (after the call, for `read`) are appended to the history of the reader or writer;
    when they fail, nothing is read or written. `read` does not change the length of its buffer.
    The history (`spec::History`) is a logical function, which is defined for every type and
    constrained by nothing else, so this does not restrict which readers and writers there are.
- **The helpers `read_vectored` and `write_vectored`** in `ring_buffer.rs` are trusted, with the
  same specification as `read` and `write`, over the concatenation of both buffers, in order.
  Readers and writers are required to behave like this by the documentation of `Read` and
  `Write`, but safe code cannot rely on it. If a reader or writer reported more bytes, the ring buffer would panic on a later
  call (and, in release builds, `len` would wrap around first); this cannot cause undefined
  behaviour, since the ring buffer is safe code.

  The `HashMap` and `HashSet` specifications assume that the keys' `Eq` and `Hash` agree with equality of their
  deep models, which holds for `String`.
- **The predicate closures are total and deterministic** (`spec::is_pure_pred`): a precondition of
  `find_item` and `get_aliases`. The callers in `sudoers/mod.rs` (`match_user`, `match_command` and
  others) are outside the verified module, so this is not checked for them. They look up users and
  groups through the system, so this assumes that the system's user and group databases do not
  change during a policy check.
- **The preconditions of `get_aliases`** (and of the correctness theorem), as in `sudoers.mlw`:
  the indices in the `VecOrd` are in bounds, alias names are unique, and the definitions are
  topologically sorted (a definition only refers to aliases before it). `sanitize_alias_table`
  is proven to guarantee these when it reports no problems; the code in `analyze` that stores its
  result in the `VecOrd` is outside the verified module. When there are problems, `sudo` still
  uses the policy, and for cyclic aliases, the "topologically sorted" assumption does not hold.
- **There are fewer than `usize::MAX` alias definitions of each kind**, a precondition of
  `sanitize_alias_table` (for counting them with `enumerate`).
- **The comparisons of timestamps that the standard library derives** behave like those that
  `creusot-std` derives when verifying (both compare the seconds, then the nanoseconds).
- **The `WithInfo` implementation for `(Tag, &Spec<Command>)`** in `sudoers/mod.rs` is outside the
  verified module; it is a trivial accessor.
- **The tools**: the Rust compiler, Creusot's translation, Why3 and the SMT solvers.

The proofs are about the code as compiled for the target architecture; the verified code does no
arithmetic, so this makes no difference.
