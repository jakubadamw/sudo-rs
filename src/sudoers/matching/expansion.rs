//! The correctness of the alias handling, as a port of the `Expansion` and `Correctness` modules
//! of `proofs/sudoers.mlw`.
//!
//! sudo-rs never expands aliases: `get_aliases` computes, for every alias, whether it matches
//! and whether it includes or excludes, and `find_item` consults that table. This module defines
//! a reference semantics in which aliases are instead expanded, i.e. replaced by their
//! definitions (negated, for a negated alias), until none remain, and proves that both give the
//! same judgement. The expansion only exists as a logical definition.
//!
//! As in `proofs/sudoers.mlw`, all aliases must be defined.
//!
//! This module is only compiled when verifying with Creusot.

use super::spec::{
    Aliases, Pred, alias_recorded, condition, contains, final_match, final_match_exists,
    final_match_index, is_final_match, item_condition, item_matched, matched_by, ordered,
    spec_matched, topologically_sorted, unique_names, who,
};
use super::{
    Def, Meta, Qualified, Spec, SpecifiedIterator, VecOrd, WithInfo, find_item, get_aliases,
};
use creusot_std::{
    logic::{Mapping, such_that},
    prelude::*,
};

/// An item to be judged: a specification together with its satellite information.
pub(super) type Item<T, I> = (Spec<T>, I);

/// The matching predicate on items.
#[logic(open(super))]
pub(super) fn matched<T, I>(aliases: Aliases, pred: Pred<T>) -> Mapping<Item<T, I>, bool> {
    pearlite! { |item: Item<T, I>| matched_by(aliases, pred, item.0) }
}

/// The judgement on a list of items: the judgement of the last matching item, or `None` if no
/// item matches. This is what `find_item` computes (see [`find_item_judgement`]).
#[logic(open(super))]
pub(super) fn judgement<T, I>(
    aliases: Aliases,
    pred: Pred<T>,
    items: Seq<Item<T, I>>,
) -> Option<I> {
    pearlite! {
        if contains(matched(aliases, pred), items) {
            let item = final_match(matched(aliases, pred), items);
            condition(aliases, item.0, item.1)
        } else {
            None
        }
    }
}

/// `table[i]` defines the alias `name`.
#[logic(open(super))]
pub(super) fn defined_at<T>(table: Seq<Def<T>>, name: Seq<char>, i: Int) -> bool {
    pearlite! { 0 <= i && i < table.len() && table[i].0@ == name }
}

/// The definition of the alias `name`; empty if it is undefined.
#[logic(open(super))]
pub(super) fn lookup_def<T>(table: Seq<Def<T>>, name: Seq<char>) -> Seq<Spec<T>> {
    pearlite! {
        if exists<i> defined_at(table, name, i) {
            table[such_that(|i| defined_at(table, name, i))].1@
        } else {
            Seq::empty()
        }
    }
}

/// `Allow` becomes `Forbid` and vice versa.
#[logic(open(super))]
pub(super) fn negate<T>(item: Spec<T>) -> Spec<T> {
    match item {
        Qualified::Allow(x) => Qualified::Forbid(x),
        Qualified::Forbid(x) => Qualified::Allow(x),
    }
}

/// Expands one item, if it is an alias: its definition, negated if the alias is negated, with the
/// satellite information of the item.
#[logic(open(super))]
pub(super) fn expand_item<T, I>(table: Seq<Def<T>>, item: Item<T, I>) -> Seq<Item<T, I>> {
    pearlite! {
        match item.0 {
            Qualified::Allow(Meta::Alias(name)) =>
                lookup_def(table, name@).map(|spec: Spec<T>| (spec, item.1)),
            Qualified::Forbid(Meta::Alias(name)) =>
                lookup_def(table, name@).map(|spec: Spec<T>| (negate(spec), item.1)),
            _ => Seq::singleton(item),
        }
    }
}

/// [`expand_item`] as a mapping.
#[logic(open(super))]
pub(super) fn expander<T, I>(table: Seq<Def<T>>) -> Mapping<Item<T, I>, Seq<Item<T, I>>> {
    pearlite! { |item: Item<T, I>| expand_item(table, item) }
}

/// Expands every alias in `items` once.
#[logic(open(super))]
pub(super) fn expand_once<T, I>(table: Seq<Def<T>>, items: Seq<Item<T, I>>) -> Seq<Item<T, I>> {
    items.flat_map(expander(table))
}

/// Expands every alias in `items`, `n` times over.
#[logic(open(super))]
#[variant(n)]
pub(super) fn expand_n<T, I>(
    table: Seq<Def<T>>,
    items: Seq<Item<T, I>>,
    n: Int,
) -> Seq<Item<T, I>> {
    pearlite! {
        if n <= 0 { items } else { expand_n(table, expand_once(table, items), n - 1) }
    }
}

/// Expands all aliases in `items`. As the alias definitions are topologically sorted, as many
/// rounds as there are definitions suffice.
#[logic(open(super))]
pub(super) fn expand_all<T, I>(table: Seq<Def<T>>, items: Seq<Item<T, I>>) -> Seq<Item<T, I>> {
    expand_n(table, items, table.len())
}

/// No item in `items` is an alias.
#[logic(open(super))]
pub(super) fn no_aliases<T, I>(items: Seq<Item<T, I>>) -> bool {
    pearlite! {
        forall<k> 0 <= k && k < items.len() ==> match who(items[k].0) {
            Meta::Alias(_) => false,
            _ => true,
        }
    }
}

/// The "level" of a specification: if it is an alias, then it is defined among the first `r`
/// alias definitions. Level 0 means: not an alias.
#[logic(open(super))]
pub(super) fn spec_level<T>(table: Seq<Def<T>>, spec: Spec<T>, r: Int) -> bool {
    pearlite! {
        match who(spec) {
            Meta::Alias(name) => exists<j> j < r && defined_at(table, name@, j),
            _ => true,
        }
    }
}

/// All items of `items` are at level `r` (see [`spec_level`]).
#[logic(open(super))]
pub(super) fn level<T, I>(table: Seq<Def<T>>, items: Seq<Item<T, I>>, r: Int) -> bool {
    pearlite! { forall<k> 0 <= k && k < items.len() ==> spec_level(table, items[k].0, r) }
}

/// Every alias that the alias definitions in `table` refer to is defined.
#[logic(open(super))]
pub(super) fn grounded<T>(table: Seq<Def<T>>) -> bool {
    pearlite! {
        forall<i, k> 0 <= i && i < table.len() && 0 <= k && k < table[i].1@.len()
            ==> spec_level(table, table[i].1@[k], table.len())
    }
}

/// The alias table `aliases` is what `get_aliases` computes for `table` (see its postcondition).
#[logic(open(super))]
pub(super) fn aliases_of<T>(aliases: Aliases, pred: Pred<T>, table: Seq<Def<T>>) -> bool {
    pearlite! {
        forall<i> 0 <= i && i < table.len() ==> alias_recorded(aliases, pred, table[i])
    }
}

/// The last match in a concatenation.
#[logic]
#[ensures(contains(pred, a.concat(b)) == (contains(pred, a) || contains(pred, b)))]
#[ensures(contains(pred, b) ==> final_match(pred, a.concat(b)) == final_match(pred, b))]
#[ensures(contains(pred, a) && !contains(pred, b)
    ==> final_match(pred, a.concat(b)) == final_match(pred, a))]
pub(super) fn concat_lemma<A>(pred: Mapping<A, bool>, a: Seq<A>, b: Seq<A>) {
    if contains(pred, b) {
        final_match_exists(pred, b);
        proof_assert!(is_final_match(
            pred,
            a.concat(b),
            a.len() + final_match_index(pred, b)
        ));
    } else if contains(pred, a) {
        final_match_exists(pred, a);
        proof_assert!(is_final_match(
            pred,
            a.concat(b),
            final_match_index(pred, a)
        ));
    }
}

/// The judgement on a concatenation: that of the second part if anything in it matches, and that
/// of the first part otherwise.
#[logic]
#[ensures(judgement(aliases, pred, a.concat(b))
    == if contains(matched(aliases, pred), b) { judgement(aliases, pred, b) }
       else { judgement(aliases, pred, a) })]
pub(super) fn judgement_concat<T, I>(
    aliases: Aliases,
    pred: Pred<T>,
    a: Seq<Item<T, I>>,
    b: Seq<Item<T, I>>,
) {
    concat_lemma(matched(aliases, pred), a, b)
}

/// Matching is preserved by a mapping that preserves the matching predicate.
#[logic]
#[requires(forall<k> 0 <= k && k < s.len() ==> pb[f[s[k]]] == pa[s[k]])]
#[ensures(contains(pb, s.map(f)) == contains(pa, s))]
#[ensures(contains(pa, s) ==> final_match(pb, s.map(f)) == f[final_match(pa, s)])]
pub(super) fn map_lemma<A, B>(
    f: Mapping<A, B>,
    pa: Mapping<A, bool>,
    pb: Mapping<B, bool>,
    s: Seq<A>,
) {
    if contains(pa, s) {
        final_match_exists(pa, s);
        proof_assert!(is_final_match(pb, s.map(f), final_match_index(pa, s)));
    }
}

/// The judgement on a specification only depends on whether it allows, and the satellite
/// information; negating it flips whether it allows.
#[logic]
#[ensures(forall<spec: Spec<T>> condition(aliases, spec, info)
    == if condition(aliases, spec, ()) == Some(()) { Some(info) } else { None })]
#[ensures(forall<spec: Spec<T>> condition(aliases, negate(spec), info)
    == if condition(aliases, spec, ()) == Some(()) { None } else { Some(info) })]
#[ensures(forall<spec: Spec<T>> who(negate(spec)) == who(spec))]
pub(super) fn condition_lemma<T, I>(aliases: Aliases, info: I) {}

/// The definition of a defined alias.
#[logic]
#[requires(unique_names(table))]
#[requires(defined_at(table, name, i))]
#[ensures(lookup_def(table, name) == table[i].1@)]
pub(super) fn lookup_def_lemma<T>(table: Seq<Def<T>>, name: Seq<char>, i: Int) {}

/// A definition only refers to aliases defined before it.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table) && grounded(table))]
#[requires(0 <= i && i < table.len())]
#[ensures(forall<k> 0 <= k && k < table[i].1@.len() ==> spec_level(table, table[i].1@[k], i))]
pub(super) fn def_level_lemma<T>(table: Seq<Def<T>>, i: Int) {}

/// Expanding a single item does not change whether it matches, nor the judgement if it does; and
/// it lowers its level.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table) && grounded(table))]
#[requires(aliases_of(aliases, pred, table))]
#[ensures(spec_level(table, item.0, r) ==>
    contains(matched(aliases, pred), expand_item(table, item)) == matched(aliases, pred)[item])]
#[ensures(spec_level(table, item.0, r) && matched(aliases, pred)[item]
    ==> judgement(aliases, pred, expand_item(table, item)) == condition(aliases, item.0, item.1))]
#[ensures(spec_level(table, item.0, r) && 0 <= r ==> level(table, expand_item(table, item), r - 1))]
pub(super) fn expand_item_lemma<T, I>(
    aliases: Aliases,
    pred: Pred<T>,
    table: Seq<Def<T>>,
    item: Item<T, I>,
    r: Int,
) {
    pearlite! {
        match who(item.0) {
            Meta::Alias(name) => {
                if exists<i> defined_at(table, name@, i) {
                    let i = such_that(|i| defined_at(table, name@, i));
                    lookup_def_lemma(table, name@, i);
                    def_level_lemma(table, i);
                    let def = table[i].1@;
                    proof_assert!(spec_level(table, item.0, r) && 0 <= r ==> i < r);
                    proof_assert!(spec_level(table, item.0, r) && 0 <= r ==>
                        forall<k> 0 <= k && k < def.len() ==> spec_level(table, def[k], r - 1));
                    let tag = item.1;
                    condition_lemma::<T, I>(aliases, tag);
                    match item.0 {
                        Qualified::Allow(_) => map_lemma(
                            |spec: Spec<T>| (spec, tag),
                            spec_matched(aliases, pred),
                            matched(aliases, pred),
                            def,
                        ),
                        Qualified::Forbid(_) => {
                            proof_assert!(forall<k> 0 <= k && k < def.len() ==>
                                matched(aliases, pred)[(negate(def[k]), tag)]
                                    == spec_matched(aliases, pred)[def[k]]);
                            map_lemma(
                                |spec: Spec<T>| (negate(spec), tag),
                                spec_matched(aliases, pred),
                                matched(aliases, pred),
                                def,
                            );
                            proof_assert!(spec_level(table, item.0, r) && 0 <= r ==>
                                forall<k> 0 <= k && k < def.len() ==>
                                    spec_level(table, negate(def[k]), r - 1));
                            proof_assert!(forall<k> 0 <= k && k < def.len() ==>
                                expand_item(table, item)[k] == (negate(def[k]), tag));
                            proof_assert!(alias_recorded(aliases, pred, table[i]));
                            proof_assert!(matched(aliases, pred)[item] ==>
                                contains(spec_matched(aliases, pred), def)
                                    && judgement(aliases, pred, expand_item(table, item))
                                        == condition(aliases,
                                            negate(final_match(spec_matched(aliases, pred), def)),
                                            tag));
                        }
                    }
                }
            }
            _ => {
                concat_lemma(matched(aliases, pred), Seq::empty(), Seq::singleton(item));
                proof_assert!(matched(aliases, pred)[item]
                    ==> is_final_match(matched(aliases, pred), Seq::singleton(item), 0));
            }
        }
    }
}

/// One round of expansion does not change the judgement, and lowers the level.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table) && grounded(table))]
#[requires(aliases_of(aliases, pred, table))]
#[ensures(level(table, items, r)
    ==> judgement(aliases, pred, expand_once(table, items)) == judgement(aliases, pred, items))]
#[ensures(level(table, items, r) && 0 <= r ==> level(table, expand_once(table, items), r - 1))]
#[variant(items.len())]
pub(super) fn expand_once_lemma<T, I>(
    aliases: Aliases,
    pred: Pred<T>,
    table: Seq<Def<T>>,
    items: Seq<Item<T, I>>,
    r: Int,
) {
    pearlite! {
        if items.len() > 0 {
            let prefix = items.subsequence(0, items.len() - 1);
            let last = items[items.len() - 1];
            proof_assert!(items.ext_eq(prefix.snoc(last)));
            proof_assert!(prefix.snoc(last).ext_eq(prefix.concat(Seq::singleton(last))));
            proof_assert!(level(table, items, r)
                ==> level(table, prefix, r) && spec_level(table, last.0, r));
            expand_once_lemma(aliases, pred, table, prefix, r);
            prefix.snoc_flat_map(last, expander(table));
            expand_item_lemma(aliases, pred, table, last, r);
            judgement_concat(aliases, pred, expand_once(table, prefix), expand_item(table, last));
            judgement_concat(aliases, pred, prefix, Seq::singleton(last));
            concat_lemma(matched(aliases, pred), Seq::empty(), Seq::singleton(last));
            proof_assert!(matched(aliases, pred)[last]
                ==> is_final_match(matched(aliases, pred), Seq::singleton(last), 0));
        }
    }
}

/// `n` rounds of expansion do not change the judgement, and lower the level by `n`.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table) && grounded(table))]
#[requires(aliases_of(aliases, pred, table))]
#[ensures(level(table, items, r) && n - 1 <= r
    ==> judgement(aliases, pred, expand_n(table, items, n)) == judgement(aliases, pred, items))]
#[ensures(level(table, items, r) && n - 1 <= r ==> level(table, expand_n(table, items, n), r - n))]
#[variant(n)]
pub(super) fn expand_n_lemma<T, I>(
    aliases: Aliases,
    pred: Pred<T>,
    table: Seq<Def<T>>,
    items: Seq<Item<T, I>>,
    n: Int,
    r: Int,
) {
    if n > 0 {
        expand_once_lemma(aliases, pred, table, items, r);
        expand_n_lemma(
            aliases,
            pred,
            table,
            expand_once(table, items),
            n - 1,
            r - 1,
        );
    }
}

/// Without aliases, the judgement does not depend on the alias table.
#[logic]
#[requires(no_aliases(items))]
#[ensures(judgement(aliases, pred, items) == judgement(other, pred, items))]
pub(super) fn no_aliases_lemma<T, I>(
    aliases: Aliases,
    other: Aliases,
    pred: Pred<T>,
    items: Seq<Item<T, I>>,
) {
    map_lemma(
        |item: Item<T, I>| item,
        matched(aliases, pred),
        matched(other, pred),
        items,
    );
}

/// **The correctness theorem**: judging items with the alias table computed by `get_aliases`
/// gives the same result as judging the fully expanded items, where no aliases remain (so that
/// any alias table gives that result).
///
/// As in `proofs/sudoers.mlw`, this requires the alias definitions to have unique names and to be
/// topologically sorted, and all aliases to be defined.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table) && grounded(table))]
#[requires(level(table, items, table.len()))]
#[requires(aliases_of(aliases, pred, table))]
#[ensures(no_aliases(expand_all(table, items)))]
#[ensures(forall<other: Aliases>
    judgement(other, pred, expand_all(table, items)) == judgement(aliases, pred, items))]
pub(super) fn expansion_correctness<T, I>(
    aliases: Aliases,
    pred: Pred<T>,
    table: Seq<Def<T>>,
    items: Seq<Item<T, I>>,
) {
    pearlite! {
        {
            expand_n_lemma(aliases, pred, table, items, table.len(), table.len());
            let _ = forall<other: Aliases> {
                no_aliases_lemma(aliases, other, pred, expand_all(table, items)) == ()
            };
        }
    }
}

/// The items that `find_item` judges, as `Item`s.
#[logic(open(super))]
pub(super) fn as_items<'a, T: 'a, W: WithInfo<Item = &'a Spec<T>>>(
    items: Seq<W>,
) -> Seq<Item<T, W::Info>> {
    pearlite! { items.map(|item: W| (*item.inner(), item.info())) }
}

/// The postcondition of `find_item` says that it computes the [`judgement`].
#[logic]
#[requires(super::spec::find_item_post(aliases, pred, items, found))]
#[ensures(found == judgement(aliases, pred, as_items(items)))]
pub(super) fn find_item_judgement<'a, T: 'a, W: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    pred: Pred<T>,
    items: Seq<W>,
    found: Option<W::Info>,
) {
    map_lemma(
        |item: W| (*item.inner(), item.info()),
        item_matched(aliases, pred),
        matched(aliases, pred),
        items,
    );
    let _ = item_condition::<T, W>;
}

/// [`find_item_judgement`], for all items.
#[logic]
#[ensures(forall<items: Seq<W>, found: Option<W::Info>>
    #[trigger(super::spec::find_item_post(aliases, pred, items, found))]
    super::spec::find_item_post(aliases, pred, items, found)
        ==> found == judgement(aliases, pred, as_items(items)))]
pub(super) fn find_item_judgement_all<'a, T: 'a, W: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    pred: Pred<T>,
) {
    let _ = find_item_judgement::<T, W>;
}

/// [`expansion_correctness`], for all items.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table) && grounded(table))]
#[requires(aliases_of(aliases, pred, table))]
#[ensures(forall<items: Seq<Item<T, I>>>
    #[trigger(judgement(aliases, pred, items))]
    level(table, items, table.len()) ==> no_aliases(expand_all(table, items))
        && forall<other: Aliases>
            judgement(other, pred, expand_all(table, items)) == judgement(aliases, pred, items))]
pub(super) fn expansion_correctness_all<T, I>(aliases: Aliases, pred: Pred<T>, table: Seq<Def<T>>) {
    let _ = expansion_correctness::<T, I>;
}

/// **The correctness theorem, for the actual code**, as `Correctness.demonstration` in
/// `proofs/sudoers.mlw`: deciding on `items` with `find_item` and the alias table computed by
/// `get_aliases` gives the same result as deciding on the fully expanded items (in which no
/// aliases remain, so that any alias table gives that result).
#[requires(super::spec::is_pure_pred(pred))]
#[requires(super::spec::vec_ord_valid(*table))]
#[requires(unique_names(ordered(*table)) && topologically_sorted(ordered(*table)))]
#[requires(grounded(ordered(*table)))]
#[requires(Iter::into_iter.precondition((items,)))]
// All aliases in the items are defined.
#[requires(forall<iter: Iter::IntoIter, produced: Seq<Iter::Item>, done: &mut Iter::IntoIter>
    Iter::into_iter.postcondition((items,), iter)
        && iter.produces(produced, *done) && done.completed()
        ==> level(ordered(*table), as_items(produced), ordered(*table).len()))]
#[ensures(exists<iter: Iter::IntoIter, produced: Seq<Iter::Item>, done: &mut Iter::IntoIter>
    Iter::into_iter.postcondition((items,), iter)
        && iter.produces(produced, *done) && done.completed() && resolve(^done)
        && no_aliases(expand_all(ordered(*table), as_items(produced)))
        && forall<other: Aliases> result == judgement(
            other,
            super::spec::pure_pred(pred),
            expand_all(ordered(*table), as_items(produced)),
        ))]
pub(super) fn demonstration<'a, P, Iter, T: 'a>(
    table: &VecOrd<Def<T>>,
    items: Iter,
    pred: &P,
) -> Option<<Iter::Item as WithInfo>::Info>
where
    P: Fn(&T) -> bool,
    Iter: IntoIterator,
    Iter::IntoIter: SpecifiedIterator,
    Iter::Item: WithInfo<Item = &'a Spec<T>>,
{
    let aliases = get_aliases(table, pred);
    proof_assert!(aliases_of(aliases@, super::spec::pure_pred(pred), ordered(*table)));
    proof_assert!({
        find_item_judgement_all::<T, Iter::Item>(aliases@, super::spec::pure_pred(pred));
        expansion_correctness_all::<T, <Iter::Item as WithInfo>::Info>(
            aliases@,
            super::spec::pure_pred(pred),
            ordered(*table),
        );
        true
    });
    find_item(items, &pred, &aliases)
}
