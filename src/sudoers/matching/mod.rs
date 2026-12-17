//! The core of the policy decision: matching (possibly negated, possibly aliased) items, where the
//! last match wins.
//!
//! This module is self-contained on purpose: it is verified with Creusot (see `proofs/README.md`),
//! which compiles this module on its own. The specifications are written as `cfg_attr(creusot, ..)`
//! attributes, which have no effect on normal builds; the logical definitions they refer to are in
//! the `spec` submodule, which is only compiled when verifying.

use std::collections::{HashMap, HashSet};

use crate::common::{HARDENED_ENUM_VALUE_0, HARDENED_ENUM_VALUE_1, HARDENED_ENUM_VALUE_2};

#[cfg(creusot)]
mod expansion;
#[cfg(creusot)]
mod spec;

// Not `creusot_std::prelude::*`, as that would shadow `Default`, `vec!` and others.
#[cfg(creusot)]
use creusot_std::{
    logic::Seq,
    macros::{ensures, invariant, logic, proof_assert, requires, snapshot},
    resolve::resolve,
    std::{
        iter::IteratorSpec,
        ops::{FnExt as _, FnOnceExt as _},
    },
};

/// Creusot needs to know what an iterator produces to verify a loop over it. This trait is a
/// no-op in normal builds; when verifying, it requires a specification of the iterator.
#[cfg(creusot)]
pub(super) trait SpecifiedIterator: IteratorSpec {}
#[cfg(creusot)]
impl<I: IteratorSpec> SpecifiedIterator for I {}
#[cfg(not(creusot))]
pub(super) trait SpecifiedIterator {}
#[cfg(not(creusot))]
impl<I: ?Sized> SpecifiedIterator for I {}

/// The Sudoers file allows negating items with the exclamation mark.
// `PartialEq` is only used in tests. (When verifying, Creusot would require a specification for it.)
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
#[derive(Clone)]
#[repr(u32)]
pub enum Qualified<T> {
    Allow(T) = HARDENED_ENUM_VALUE_0,
    Forbid(T) = HARDENED_ENUM_VALUE_1,
}

/// This enum allows items to use the ALL wildcard or be specified with aliases, or directly.
/// (Maybe this is better defined not as a Token but simply directly as an implementation of [crate::sudoers::basic_parser::Parse])
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
#[repr(u32)]
pub enum Meta<T> {
    All = HARDENED_ENUM_VALUE_0,
    Only(T) = HARDENED_ENUM_VALUE_1,
    Alias(String) = HARDENED_ENUM_VALUE_2,
}

/// Type aliases; many items can be replaced by ALL, aliases, and negated.
pub type Spec<T> = Qualified<Meta<T>>;
pub type SpecList<T> = Vec<Spec<T>>;

pub struct Def<T>(pub String, pub SpecList<T>);

/// A vector with a list defining the order in which it needs to be processed
pub(super) struct VecOrd<T>(pub(super) Vec<usize>, pub(super) Vec<T>);

impl<T> Default for VecOrd<T> {
    fn default() -> Self {
        VecOrd(Vec::default(), Vec::default())
    }
}

impl<T> VecOrd<T> {
    #[cfg_attr(creusot, requires(spec::vec_ord_valid(*self)))]
    pub(super) fn iter(&self) -> impl DoubleEndedIterator<Item = &T> + Clone {
        self.0.iter().map(|&i| &self.1[i])
    }
}

/// A type to represent positive or negative association with an alias; i.e. if a key maps to true,
/// the alias affirms membership, if a key maps to false, the alias denies membership; if a key
/// isn't present membership is affirmed nor denied
pub(super) type FoundAliases = HashMap<String, bool>;

/// Find an item matching a certain predicate in an collection (optionally attributed) list of
/// identifiers; identifiers can be directly identifying, wildcards, and can either be positive or
/// negative (i.e. preceeded by an even number of exclamation marks in the sudoers file)
// The result is the judgement of the *last* matching item; see `spec::find_item_post`.
#[cfg_attr(creusot, requires(spec::is_pure_pred(*matches)))]
#[cfg_attr(creusot, requires(Iter::into_iter.precondition((items,))))]
#[cfg_attr(creusot, ensures(
    exists<iter: Iter::IntoIter, produced: Seq<Iter::Item>, done: &mut Iter::IntoIter>
        Iter::into_iter.postcondition((items,), iter)
        && iter.produces(produced, *done) && done.completed() && resolve(^done)
        && spec::find_item_post(aliases@, spec::pure_pred(*matches), produced, result)
        && spec::find_item_inv_exists(aliases@, spec::pure_pred(*matches), produced)
        && spec::find_item_inv(aliases@, spec::pure_pred(*matches), produced, result)
))]
pub(super) fn find_item<'a, Predicate, Iter, T: 'a>(
    items: Iter,
    matches: &Predicate,
    aliases: &FoundAliases,
) -> Option<<Iter::Item as WithInfo>::Info>
where
    Predicate: Fn(&T) -> bool,
    Iter: IntoIterator,
    Iter::IntoIter: SpecifiedIterator,
    Iter::Item: WithInfo<Item = &'a Spec<T>>,
{
    let mut result = None;
    #[cfg_attr(creusot, invariant(
        spec::find_item_inv_exists(aliases@, spec::pure_pred(*matches), *produced)
    ))]
    #[cfg_attr(creusot, invariant(
        spec::find_item_inv(aliases@, spec::pure_pred(*matches), *produced, result)
    ))]
    for item in items {
        let (judgement, who) = match item.as_inner() {
            Qualified::Forbid(x) => (false, x),
            Qualified::Allow(x) => (true, x),
        };
        let info = || item.into_info();
        match who {
            Meta::All => result = judgement.then(info),
            Meta::Only(ident) if matches(ident) => result = judgement.then(info),
            Meta::Alias(id) if aliases.contains_key(id) => {
                result = if aliases[id] {
                    judgement.then(info)
                } else {
                    // in this case, an explicit negation in the alias applies
                    (!judgement).then(info)
                }
            }
            _ => {}
        };
    }

    result
}

/// A interface to access optional "satellite data"
pub(super) trait WithInfo {
    type Item;
    type Info;

    /// The logical model of [`WithInfo::as_inner`].
    #[cfg(creusot)]
    #[logic]
    fn inner(self) -> Self::Item;

    /// The logical model of [`WithInfo::into_info`].
    #[cfg(creusot)]
    #[logic]
    fn info(self) -> Self::Info;

    #[cfg_attr(creusot, ensures(result == self.inner()))]
    fn as_inner(&self) -> Self::Item;

    #[cfg_attr(creusot, ensures(result == self.info()))]
    fn into_info(self) -> Self::Info;
}

/// A specific interface for `Spec<T>` --- we can't make a generic one;
/// A `Spec<T>` does not contain any additional information.
impl<'a, T> WithInfo for &'a Spec<T> {
    type Item = &'a Spec<T>;
    type Info = ();

    #[cfg(creusot)]
    #[logic(open)]
    fn inner(self) -> &'a Spec<T> {
        self
    }

    #[cfg(creusot)]
    #[logic(open)]
    fn info(self) {}

    #[cfg_attr(creusot, ensures(result == self.inner()))]
    fn as_inner(&self) -> &'a Spec<T> {
        self
    }

    #[cfg_attr(creusot, ensures(result == self.info()))]
    fn into_info(self) {}
}

/// Find all the aliases that a object is a member of; this requires [super::sanitize_alias_table] to have run first;
/// I.e. this function should not be "pub".
#[cfg_attr(creusot, requires(spec::is_pure_pred(pred)))]
#[cfg_attr(creusot, requires(spec::vec_ord_valid(*table)))]
#[cfg_attr(creusot, requires(spec::unique_names(spec::ordered(*table))))]
#[cfg_attr(creusot, requires(spec::topologically_sorted(spec::ordered(*table))))]
#[cfg_attr(creusot, ensures(forall<i> 0 <= i && i < spec::ordered(*table).len() ==>
    spec::alias_recorded(result@, spec::pure_pred(pred), spec::ordered(*table)[i])))]
#[cfg_attr(creusot, ensures(
    spec::only_recorded_from(result@, spec::ordered(*table), spec::ordered(*table).len())
))]
pub(super) fn get_aliases<Predicate, T>(table: &VecOrd<Def<T>>, pred: &Predicate) -> FoundAliases
where
    Predicate: Fn(&T) -> bool,
{
    use std::iter::once;
    let all = Qualified::Allow(Meta::All);

    let mut set = HashMap::new();
    // This is `for Def(id, list) in table.iter()` with `VecOrd::iter` inlined, as Creusot cannot
    // specify functions that return `impl Trait`.
    #[cfg_attr(creusot, invariant(
        spec::get_aliases_inv(set@, spec::pure_pred(pred), spec::ordered(*table), produced.len())
    ))]
    // Invoking these lemmas makes them available to the provers when proving the loop body.
    #[cfg_attr(creusot, invariant(produced.len() < spec::ordered(*table).len() ==>
        spec::get_aliases_step(set@, spec::pure_pred(pred), spec::ordered(*table), produced.len())
            == ()
    ))]
    #[cfg_attr(creusot, invariant(spec::slice_iter_lemma::<Spec<T>>() == ()))]
    #[cfg_attr(creusot, invariant(spec::once_chain_lemma::<Spec<T>>() == ()))]
    #[cfg_attr(creusot, invariant(spec::spec_items_lemma(set@, spec::pure_pred(pred)) == ()))]
    #[cfg_attr(creusot, invariant(spec::prepend_all_lemma(set@, spec::pure_pred(pred)) == ()))]
    #[cfg_attr(creusot, invariant(
        spec::only_recorded_from(set@, spec::ordered(*table), produced.len())
    ))]
    for &i in &table.0 {
        let Def(id, list) = &table.1[i];
        #[cfg(creusot)]
        proof_assert!(0 < produced.len() && produced.len() <= spec::ordered(*table).len()
            && spec::ordered(*table)[produced.len() - 1].0@ == id@
            && spec::ordered(*table)[produced.len() - 1].1@ == list@);
        if find_item(list, &pred, &set).is_some() {
            set.insert(id.clone(), true);
        } else if find_item(once(&all).chain(list), &pred, &set).is_none() {
            // the item wasn't found even if we prepend ALL to the list of definitions; that means
            // it is explicitly excluded by the alias definition.
            set.insert(id.clone(), false);
        }
    }

    set
}

/// A problem in the alias definitions, found by [`sanitize_alias_table`].
pub(super) enum AliasProblem<'a> {
    /// An alias is defined more than once.
    Duplicate(&'a String),
    /// An alias that is used is not defined.
    Undefined(&'a String),
    /// An alias is (directly or indirectly) defined in terms of itself.
    Recursive(&'a String),
}

/// Alias definition inin a Sudoers file can come in any order; and aliases can refer to other aliases, etc.
/// It is much easier if they are presented in a "definitional order" (i.e. aliases that use other aliases occur later)
/// At the same time, this is a good place to detect problems in the aliases, such as unknown aliases and cycles.
// The resulting order is valid for a `VecOrd` and has unique names; if no problems are reported, it is
// topologically sorted. These are the preconditions of `get_aliases`.
#[cfg_attr(creusot, requires(diagnostics@.len() == 0))]
#[cfg_attr(creusot, requires(table@.len() < usize::MAX@))]
#[cfg_attr(creusot, ensures(forall<k> 0 <= k && k < result@.len() ==> result@[k]@ < table@.len()))]
#[cfg_attr(creusot, ensures(spec::unique_names(spec::ordered_of(result@, table@))))]
#[cfg_attr(creusot, ensures((^diagnostics)@.len() == 0
    ==> spec::topologically_sorted(spec::ordered_of(result@, table@))))]
pub(super) fn sanitize_alias_table<'a, T>(
    table: &'a Vec<Def<T>>,
    diagnostics: &mut Vec<AliasProblem<'a>>,
) -> Vec<usize> {
    #[cfg_attr(creusot, ensures(match *item {
        Qualified::Allow(x) => *result == x,
        Qualified::Forbid(x) => *result == x,
    }))]
    fn remqualify<U>(item: &Qualified<U>) -> &U {
        match item {
            Qualified::Allow(x) => x,
            Qualified::Forbid(x) => x,
        }
    }

    // perform a topological sort (hattip david@tweedegolf.com) to produce a derangement
    struct Visitor<'a, 'b, T> {
        seen: HashSet<usize>,
        table: &'a Vec<Def<T>>,
        order: Vec<usize>,
        diagnostics: &'b mut Vec<AliasProblem<'a>>,
    }

    impl<'a, T> Visitor<'a, '_, T> {
        #[cfg_attr(creusot, ensures((^self).table == self.table))]
        #[cfg_attr(creusot, ensures((^self).seen == self.seen && (^self).order == self.order))]
        #[cfg_attr(creusot, ensures((^self).diagnostics@.len() == self.diagnostics@.len() + 1))]
        #[cfg_attr(creusot, ensures(^(^self).diagnostics == ^self.diagnostics))]
        fn complain(&mut self, problem: AliasProblem<'a>) {
            self.diagnostics.push(problem)
        }

        // `seen` and `order` grow, and a depth-first search from `pos` has finished, unless a
        // problem was reported.
        #[cfg_attr(creusot, requires(pos@ < self.table@.len()))]
        #[cfg_attr(creusot, requires(spec::first_def(self.table@, self.table@[pos@].0@, pos@)))]
        #[cfg_attr(creusot, requires(spec::dfs_state(self.table@, self.seen@, self.order@)))]
        #[cfg_attr(creusot, requires(self.diagnostics@.len() == 0
            ==> spec::dfs_closed(self.table@, self.order@)))]
        #[cfg_attr(creusot, ensures((^self).table == self.table))]
        #[cfg_attr(creusot, ensures(spec::dfs_state(self.table@, (^self).seen@, (^self).order@)))]
        #[cfg_attr(creusot, ensures(forall<x> self.seen@.contains(&x) ==> (^self).seen@.contains(&x)))]
        #[cfg_attr(creusot, ensures((^self).seen@.contains(&pos@)))]
        #[cfg_attr(creusot, ensures(self.order@.len() <= (^self).order@.len()
            && forall<k> 0 <= k && k < self.order@.len() ==> (^self).order@[k] == self.order@[k]))]
        #[cfg_attr(creusot, ensures(forall<k> self.order@.len() <= k && k < (^self).order@.len()
            ==> !self.seen@.contains(&(^self).order@[k]@)))]
        #[cfg_attr(creusot, ensures(self.diagnostics@.len() <= (^self).diagnostics@.len()))]
        #[cfg_attr(creusot, ensures(^(^self).diagnostics == ^self.diagnostics))]
        #[cfg_attr(creusot, ensures((^self).diagnostics@.len() == 0
            ==> spec::dfs_closed(self.table@, (^self).order@) && (^self).order@.contains(pos)))]
        fn visit(&mut self, pos: usize) {
            #[cfg(creusot)]
            let entry = snapshot!(*self);
            if self.seen.insert(pos) {
                let Def(_, members) = &self.table[pos];
                #[cfg_attr(creusot, invariant(self.table == entry.table))]
                #[cfg_attr(creusot, invariant(^self.diagnostics == ^entry.diagnostics))]
                #[cfg_attr(creusot, invariant(entry.diagnostics@.len() <= self.diagnostics@.len()))]
                #[cfg_attr(creusot, invariant(spec::dfs_state(self.table@, self.seen@, self.order@)))]
                #[cfg_attr(creusot, invariant(*members == self.table@[pos@].1))]
                #[cfg_attr(creusot, invariant(self.seen@.contains(&pos@) && !entry.seen@.contains(&pos@)
                    && forall<x> entry.seen@.contains(&x) ==> self.seen@.contains(&x)))]
                #[cfg_attr(creusot, invariant(entry.order@.len() <= self.order@.len()
                    && forall<k> 0 <= k && k < entry.order@.len()
                        ==> self.order@[k] == entry.order@[k]))]
                #[cfg_attr(creusot, invariant(forall<k> entry.order@.len() <= k && k < self.order@.len()
                    ==> !entry.seen@.contains(&self.order@[k]@) && self.order@[k] != pos))]
                #[cfg_attr(creusot, invariant(self.diagnostics@.len() == 0
                    ==> spec::dfs_closed(self.table@, self.order@)
                        && forall<j, d> 0 <= j && j < produced.len()
                            && spec::depends_on(self.table@, *produced[j], d)
                            ==> exists<p> 0 <= p && p < self.order@.len() && self.order@[p]@ == d))]
                #[cfg_attr(creusot, invariant(spec::slice_iter_lemma::<Spec<T>>() == ()))]
                for elem in members {
                    let Meta::Alias(name) = remqualify(elem) else {
                        continue;
                    };
                    let Some(dependency) = self.table.iter().position(|Def(id, _)| id == name)
                    else {
                        self.complain(AliasProblem::Undefined(name));
                        continue;
                    };
                    self.visit(dependency);
                }
                #[cfg(creusot)]
                proof_assert!(
                    spec::dfs_finish(self.table@, self.seen@, self.order@, pos) == ()
                        && (self.diagnostics@.len() == 0
                            ==> forall<k, d> 0 <= k && k < members@.len()
                                && spec::depends_on(self.table@, members@[k], d)
                                ==> exists<p> 0 <= p && p < self.order@.len()
                                    && self.order@[p]@ == d)
                );
                self.order.push(pos);
            } else if !self.order.contains(&pos) {
                let Def(id, _) = &self.table[pos];
                self.complain(AliasProblem::Recursive(id));
            }
        }
    }

    let mut visitor = Visitor {
        seen: HashSet::new(),
        table,
        order: Vec::with_capacity(table.len()),
        diagnostics,
    };

    let mut dupe = HashSet::new();
    #[cfg(creusot)]
    let initial = snapshot!(visitor);
    #[cfg_attr(creusot, invariant(^visitor.diagnostics == ^initial.diagnostics))]
    #[cfg_attr(creusot, invariant(visitor.table == table))]
    #[cfg_attr(creusot, invariant(spec::dfs_state(table@, visitor.seen@, visitor.order@)))]
    #[cfg_attr(creusot, invariant(visitor.diagnostics@.len() == 0
        ==> spec::dfs_closed(table@, visitor.order@)))]
    #[cfg_attr(creusot, invariant(forall<x: Seq<char>> dupe@.contains(&x)
        == exists<j> 0 <= j && j < produced.len() && table@[j].0@ == x))]
    #[cfg_attr(creusot, invariant(spec::dfs_result(table@, visitor.seen@, visitor.order@) == ()))]
    for (i, Def(name, _)) in table.iter().enumerate() {
        if !dupe.insert(name) {
            visitor.complain(AliasProblem::Duplicate(name));
        } else {
            visitor.visit(i);
        }
    }

    #[cfg(creusot)]
    proof_assert!(visitor.diagnostics@.len() == 0
        ==> spec::topologically_sorted(spec::ordered_of(visitor.order@, table@)));
    visitor.order
}
