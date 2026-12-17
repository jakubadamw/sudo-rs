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

The specifications are attached to the code as `#[cfg_attr(creusot, ...)]` attributes, and the
logical definitions and lemmas are in `src/sudoers/matching/spec.rs`, which is only compiled when
verifying. Normal builds are not affected, and do not depend on Creusot.

## How to run the proofs

1. Install Creusot **v0.16.0**, in one of these ways:

   - **With [Nix](https://nixos.org/download/)** (quickest; for x86_64 Linux and Apple silicon).
     This downloads Why3 and the provers from Creusot's binary cache, and only compiles Creusot
     itself. It needs about 5 GB of disk space, but neither `rustup` nor `opam`. It opens a shell in
     which to run the commands below:

     ```sh
     NIXPKGS_ALLOW_UNFREE=1 nix shell --impure --accept-flake-config \
       --extra-experimental-features "nix-command flakes" \
       github:creusot-rs/creusot/v0.16.0
     ```

     `NIXPKGS_ALLOW_UNFREE` is needed for Alt-Ergo, which is not free software. If Nix warns about
     an "untrusted flake configuration setting", it ignores the binary cache and builds OCaml and
     Why3 from source: add your user to `trusted-users` in `nix.conf`, or add the cache there (see
     `nixConfig` in Creusot's `flake.nix`).

   - **With Creusot's installer**, following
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

The proofs are not checked in CI. After changing anything in `src/sudoers/matching/`, run
`cargo creusot` and commit the updated files in `why3find.proofs/`. These files are generated: they
record which prover proves which goal, and need no review beyond replaying them.

### Timing

On an Apple M4 Max (16 cores):

- Compiling `creusot-std` and translating the module, then checking all proofs (38 files):
  about 22 seconds.
- Checking all proofs again (without any caches): about 6 seconds; about 14 seconds when limited
  to 2 parallel provers.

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
- `proofs/creusot/` is a separate crate that compiles exactly that module (through a `#[path]`
  attribute), with `creusot-std` as a dependency. So `creusot-std` (which is LGPL-licensed) appears
  neither in sudo-rs's `Cargo.toml` nor in its `Cargo.lock`. The crate is not part of a workspace
  and is excluded from the published package.
- Creusot cannot verify the whole sudo-rs crate: it requires a specification (a `DeepModel`) for
  every `PartialEq` implementation, and would need many other changes in unrelated code. Hence
  the self-contained module.

### Changes to the Rust code

All changes keep the behaviour identical, and the existing tests pass.

1. **The verified code was moved to `src/sudoers/matching/mod.rs`** (from `sudoers/mod.rs`,
   `ast.rs` and `tokens.rs`) and re-exported from the original modules. This lets Creusot compile
   just this code (see above). Some items became `pub(super)` as a result. Apart from this and the
   points below, the code is unchanged.
2. **`PartialEq` on `Qualified` is now only derived in tests**, like it already was for `Meta`.
   Only the tests use it. Under Creusot, a derived `PartialEq` requires a logical model of the type
   (a `DeepModel`), which Creusot cannot derive for enums with `#[repr(u32)]` discriminants.
3. **`find_item` has an extra bound, `Iter::IntoIter: SpecifiedIterator`.** In normal builds, every
   type implements this trait, so it has no effect. When verifying, it requires the iterator to
   have a Creusot specification, which is needed to say anything about what the loop sees.
4. **`get_aliases` iterates over `&table.0` and indexes `table.1`**, instead of calling
   `VecOrd::iter`. This is `VecOrd::iter` inlined. Creusot cannot attach a specification to a
   function that returns `impl Trait`, so the loop would know nothing about the items.
5. **`get_aliases` has one ghost assertion** (`#[cfg(creusot)] proof_assert!(..)`) at the start
   of its loop body, which relates the current definition to the table. It is removed from normal
   builds, like the specifications.
6. **`Cargo.toml` declares the `creusot` cfg** (in `[lints.rust]`), to avoid `unexpected_cfgs`
   warnings.

## Trusted assumptions

The proofs rely on the following, which are not themselves verified:

- **Specifications of the standard library.** Those provided by `creusot-std` (e.g. for `Vec`,
  slice iterators, `Once`, `Chain`, `bool::then` and closures), plus these, written for this proof
  in `src/sudoers/matching/spec.rs` (`extern_spec!`):
  - `HashMap::new`, `HashMap::contains_key`, `HashMap::insert` and indexing (`Index`), in terms of a
    finite map from the keys' deep models to the values;
  - `String::clone` returns a string with the same contents.

  The `HashMap` specifications assume that the keys' `Eq`, `Hash` and `Borrow` agree with equality
  of their deep models, which holds for `String`, and that the hasher is deterministic, which holds
  for the default one.
- **The predicate closures are total and deterministic** (`spec::is_pure_pred`): a precondition of
  `find_item` and `get_aliases`. The callers in `sudoers/mod.rs` (`match_user`, `match_command` and
  others) are outside the verified module, so this is not checked for them. They look up users and
  groups through the system, so this assumes that the system's user and group databases do not
  change during a policy check.
- **The preconditions of `get_aliases`** (and of the correctness theorem), as in `sudoers.mlw`:
  the indices in the `VecOrd` are in bounds, alias names are unique, and the definitions are
  topologically sorted (a definition only refers to aliases before it). These should be
  guaranteed by `sanitize_alias_table`, which is not verified. Note that `sanitize_alias_table`
  reports cyclic alias definitions as errors, but still includes them in the order, and `sudo`
  then uses the policy anyway. For such files, the "topologically sorted" assumption does not
  hold.
- **The `WithInfo` implementation for `(Tag, &Spec<Command>)`** in `sudoers/mod.rs` is outside the
  verified module; it is a trivial accessor.
- **The iterators passed to `find_item` behave like iterators**: `find_item` is proven for any
  iterator that satisfies Creusot's iterator laws. Some callers in `sudoers/mod.rs` pass iterators
  that have no Creusot specification (e.g. those built by `distribute_tags`), so this is not checked
  for them.
- **The tools**: the Rust compiler, Creusot's translation, Why3 and the SMT solvers.

## What is not covered

- Only the matching of one list of items, and the alias tables, are verified. How sudo-rs combines
  the results for users, hosts, run-as users and commands into a decision (`check_permission` in
  `sudoers/mod.rs`) is not, and neither are the parser and the predicates (e.g. `match_command`).
- The correctness theorem uses one predicate for both `get_aliases` and `find_item`. For the
  run-as group (`sudo -g`), sudo-rs uses two: `match_group_alias` for the `Runas_Alias` definitions
  and `match_group` for the items. The properties of `find_item` and `get_aliases` hold for each
  call on its own, but the theorem about expanding the aliases does not cover their combination.

The proofs are about the code as compiled for the target architecture; the verified code does no
arithmetic, so this makes no difference.
