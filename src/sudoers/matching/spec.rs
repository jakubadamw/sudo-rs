//! Creusot specifications for the policy logic in the parent module.
//!
//! This module is only compiled when verifying sudo-rs with Creusot (i.e. under `cfg(creusot)`);
//! it has no effect on normal builds. It is a port of the WhyML model in `proofs/sudoers.mlw`,
//! but the specifications here are attached to (and proven for) the actual Rust code.
//!
//! See `proofs/README.md` for how to run the proofs, and for the list of trusted assumptions.

use super::{Def, Meta, Qualified, Spec, VecOrd, WithInfo};
use creusot_std::{
    invariant::inv,
    logic::{FMap, FSet, Mapping, such_that},
    prelude::*,
    std::{iter::ChainExt, slice::SliceExt},
};
use std::{
    alloc::Allocator,
    borrow::Borrow,
    collections::{HashMap, HashSet},
    hash::{BuildHasher, Hash},
    iter::{Chain, Once},
    slice::Iter,
};

/// The logical model of [`super::FoundAliases`]: a finite map from alias names to booleans.
pub(super) type Aliases = FMap<Seq<char>, bool>;

/// The predicate of `find_item` and `get_aliases` modelled as a logical (i.e. pure) function.
pub(super) type Pred<T> = Mapping<T, bool>;

/// A closure can be used as a logical predicate if it is total and deterministic.
#[logic(open(super), prophetic)]
pub(super) fn is_pure_pred<T, P: Fn(&T) -> bool>(pred: P) -> bool {
    pearlite! {
        forall<x: &T> pred.precondition((x,)) &&
            !(pred.postcondition((x,), true) && pred.postcondition((x,), false))
    }
}

/// The logical function computed by a closure satisfying [`is_pure_pred`].
#[logic(open(super), prophetic)]
pub(super) fn pure_pred<T, P: Fn(&T) -> bool>(pred: P) -> Pred<T> {
    pearlite! { |x: T| pred.postcondition((&x,), true) }
}

/// Who an item is about.
#[logic(open(super))]
pub(super) fn who<T>(item: Spec<T>) -> Meta<T> {
    match item {
        Qualified::Allow(x) => x,
        Qualified::Forbid(x) => x,
    }
}

/// The judgement on a matched item: `Some(info)` if access is allowed, `None` if it is denied.
#[logic(open(super))]
pub(super) fn condition<T, Info>(aliases: Aliases, item: Spec<T>, info: Info) -> Option<Info> {
    pearlite! {
        match item {
            Qualified::Allow(Meta::Alias(name)) =>
                if aliases.lookup(name@) == Some(true) { Some(info) } else { None },
            Qualified::Forbid(Meta::Alias(name)) =>
                if aliases.lookup(name@) == Some(true) { None } else { Some(info) },
            Qualified::Allow(_) => Some(info),
            Qualified::Forbid(_) => None,
        }
    }
}

/// Whether an item matches, given the predicate and the aliases that were matched.
#[logic(open(super))]
pub(super) fn matched_by<T>(aliases: Aliases, pred: Pred<T>, item: Spec<T>) -> bool {
    pearlite! {
        match who(item) {
            Meta::All => true,
            Meta::Only(x) => pred[x],
            Meta::Alias(name) => aliases.contains(&name@),
        }
    }
}

/// Lifts [`matched_by`] to anything that carries a specification.
#[logic(open(super))]
pub(super) fn item_matched<'a, T: 'a, I: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    pred: Pred<T>,
) -> Mapping<I, bool> {
    pearlite! { |item: I| matched_by(aliases, pred, *item.inner()) }
}

/// Lifts [`condition`] to anything that carries a specification.
#[logic(open(super))]
pub(super) fn item_condition<'a, T: 'a, I: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    item: I,
) -> Option<I::Info> {
    condition(aliases, *item.inner(), item.info())
}

/// Some element of `items` satisfies `pred`.
#[logic(open(super))]
pub(super) fn contains<A>(pred: Mapping<A, bool>, items: Seq<A>) -> bool {
    pearlite! { exists<i> 0 <= i && i < items.len() && pred[items[i]] }
}

/// `items[i]` is the last element of `items` that satisfies `pred`.
#[logic(open(super))]
pub(super) fn is_final_match<A>(pred: Mapping<A, bool>, items: Seq<A>, i: Int) -> bool {
    pearlite! {
        0 <= i && i < items.len() && pred[items[i]] &&
            forall<k> i < k && k < items.len() ==> !pred[items[k]]
    }
}

/// The index of the last element of `items` that satisfies `pred` (if there is one).
#[logic(open(super))]
#[ensures(forall<i> is_final_match(pred, items, i) ==> result == i)]
pub(super) fn final_match_index<A>(pred: Mapping<A, bool>, items: Seq<A>) -> Int {
    pearlite! {
        if exists<i> is_final_match(pred, items, i) {
            such_that(|i| is_final_match(pred, items, i))
        } else {
            -1
        }
    }
}

/// The last element of `items` that satisfies `pred` (if there is one).
#[logic(open(super))]
pub(super) fn final_match<A>(pred: Mapping<A, bool>, items: Seq<A>) -> A {
    pearlite! { items[final_match_index(pred, items)] }
}

/// If an element satisfying `pred` exists, then so does a final match.
#[logic]
#[requires(contains(pred, items))]
#[ensures(is_final_match(pred, items, final_match_index(pred, items)))]
#[variant(items.len())]
pub(super) fn final_match_exists<A>(pred: Mapping<A, bool>, items: Seq<A>) {
    pearlite! {
        if !pred[items[items.len() - 1]] {
            final_match_exists(pred, items.subsequence(0, items.len() - 1))
        }
    }
}

/// How `contains` and `is_final_match` change when an element is appended.
#[logic]
#[ensures(forall<x: A> contains(pred, items.concat(Seq::singleton(x))) == (contains(pred, items) || pred[x]))]
#[ensures(forall<x: A, j> is_final_match(pred, items.concat(Seq::singleton(x)), j)
    == if pred[x] { j == items.len() } else { is_final_match(pred, items, j) })]
#[ensures(forall<x: A, j> 0 <= j && j < items.len() ==> items.concat(Seq::singleton(x))[j] == items[j])]
#[ensures(forall<x: A> items.concat(Seq::singleton(x))[items.len()] == x)]
pub(super) fn append_lemma<A>(pred: Mapping<A, bool>, items: Seq<A>) {}

/// The loop invariant of `find_item`, part 1: a final match exists among the items seen so far
/// if any item matched at all. (The first conjunct is trivial, but provides the provers with a
/// witness for the existentials.)
#[logic(open(super))]
pub(super) fn find_item_inv_exists<'a, T: 'a, I: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    pred: Pred<T>,
    items: Seq<I>,
) -> bool {
    pearlite! {
        let matched = item_matched(aliases, pred);
        append_lemma(matched, items) == ()
            && (items.len() > 0 && matched[items[items.len() - 1]]
                ==> is_final_match(matched, items, items.len() - 1))
            && (contains(matched, items) ==> exists<j> is_final_match(matched, items, j))
    }
}

/// The loop invariant of `find_item`, part 2: like `find_item_post`, but stated in terms of
/// indices (as in `proofs/sudoers.mlw`), which is easier for the provers. Together with part 1,
/// it implies `find_item_post`.
#[logic(open(super))]
pub(super) fn find_item_inv<'a, T: 'a, I: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    pred: Pred<T>,
    items: Seq<I>,
    found: Option<I::Info>,
) -> bool {
    pearlite! {
        let matched = item_matched(aliases, pred);
        append_lemma(matched, items) == ()
            && (found != None ==> contains(matched, items))
            && forall<j> is_final_match(matched, items, j)
                ==> item_condition(aliases, items[j]) == found
    }
}

/// The postcondition of `find_item`, as in `proofs/sudoers.mlw`.
#[logic(open(super))]
pub(super) fn find_item_post<'a, T: 'a, I: WithInfo<Item = &'a Spec<T>>>(
    aliases: Aliases,
    pred: Pred<T>,
    items: Seq<I>,
    found: Option<I::Info>,
) -> bool {
    pearlite! {
        let matched = item_matched(aliases, pred);
        match found {
            Some(_) => contains(matched, items)
                && item_condition(aliases, final_match(matched, items)) == found,
            None => contains(matched, items)
                ==> item_condition(aliases, final_match(matched, items)) == None,
        }
    }
}

/// A `VecOrd` is valid if all its indices are in bounds; `sanitize_alias_table` ensures this.
#[logic(open(super))]
pub(super) fn vec_ord_valid<T>(table: VecOrd<T>) -> bool {
    pearlite! { forall<i> 0 <= i && i < table.0@.len() ==> table.0@[i]@ < table.1@.len() }
}

/// The elements of a `VecOrd`, in the order given by its indices.
#[logic(open(super))]
pub(super) fn ordered<T>(table: VecOrd<T>) -> Seq<T> {
    pearlite! { Seq::create(table.0@.len(), |i| table.1@[table.0@[i]@]) }
}

/// The alias definitions in `table`, in the order in which `get_aliases` processes them, have
/// unique names.
#[logic(open(super))]
pub(super) fn unique_names<T>(table: Seq<Def<T>>) -> bool {
    pearlite! {
        forall<i, j> 0 <= i && i < j && j < table.len() ==> table[i].0@ != table[j].0@
    }
}

/// `item` refers to the alias named `name`.
#[logic(open(super))]
pub(super) fn refers_to<T>(item: Spec<T>, name: Seq<char>) -> bool {
    pearlite! {
        match who(item) {
            Meta::Alias(alias) => alias@ == name,
            _ => false,
        }
    }
}

/// The alias definitions in `table` are topologically sorted: a definition only refers to
/// aliases that are defined before it.
#[logic(open(super))]
pub(super) fn topologically_sorted<T>(table: Seq<Def<T>>) -> bool {
    pearlite! {
        forall<i, j> 0 <= i && i <= j && j < table.len() ==>
            forall<k> 0 <= k && k < table[i].1@.len() ==> !refers_to(table[i].1@[k], table[j].0@)
    }
}

/// The matching predicate on specifications (rather than on items carrying them).
#[logic(open(super))]
pub(super) fn spec_matched<T>(aliases: Aliases, pred: Pred<T>) -> Mapping<Spec<T>, bool> {
    pearlite! { |item: Spec<T>| matched_by(aliases, pred, item) }
}

/// The postcondition of `get_aliases` for one alias definition, as in `proofs/sudoers.mlw`: the
/// resulting table records whether the identifier is a member of the alias, and if so, whether
/// it is included in (`true`) or excluded from (`false`) it.
#[logic(open(super))]
pub(super) fn alias_recorded<T>(aliases: Aliases, pred: Pred<T>, def: Def<T>) -> bool {
    pearlite! {
        let matched = spec_matched(aliases, pred);
        let specs = def.1@;
        (aliases.contains(&def.0@) == contains(matched, specs))
            && (aliases.contains(&def.0@) ==>
                (aliases.lookup(def.0@) == Some(true))
                    == (condition(aliases, final_match(matched, specs), ()) == Some(())))
    }
}

/// [`alias_recorded`], stated in terms of indices, which is easier for the provers.
#[logic(open(super))]
#[ensures(result ==> alias_recorded(aliases, pred, def))]
pub(super) fn alias_recorded_at<T>(aliases: Aliases, pred: Pred<T>, def: Def<T>) -> bool {
    pearlite! {
        let matched = spec_matched(aliases, pred);
        let specs = def.1@;
        // The lemma proves the postcondition.
        final_match_exists_if_any(matched, specs) == ()
            && (aliases.contains(&def.0@) == contains(matched, specs))
            && (aliases.contains(&def.0@) ==> forall<j> is_final_match(matched, specs, j) ==>
                (aliases.lookup(def.0@) == Some(true))
                    == (condition(aliases, specs[j], ()) == Some(())))
    }
}

/// [`final_match_exists`] without a precondition.
#[logic]
#[ensures(contains(pred, items) ==> is_final_match(pred, items, final_match_index(pred, items)))]
pub(super) fn final_match_exists_if_any<A>(pred: Mapping<A, bool>, items: Seq<A>) {
    pearlite! {
        if contains(pred, items) {
            final_match_exists(pred, items)
        }
    }
}

/// What an exhausted slice iterator has produced: (references to) all the elements of the slice.
#[logic]
#[ensures(forall<slice: &[A], produced: Seq<&A>, rest: &[A]>
    slice.to_ref_seq() == produced.concat(rest.to_ref_seq()) && rest@ == Seq::empty()
        ==> produced.len() == slice@.len()
            && forall<k> 0 <= k && k < produced.len() ==> *produced[k] == slice@[k])]
pub(super) fn slice_iter_lemma<A>() {}

/// Matching on (references to) specifications is the same as matching on the specifications.
#[logic]
#[ensures(forall<items: Seq<&Spec<T>>, specs: Seq<Spec<T>>>
    items.len() == specs.len() && (forall<k> 0 <= k && k < specs.len() ==> *items[k] == specs[k])
        ==> contains(item_matched(aliases, pred), items) == contains(spec_matched(aliases, pred), specs)
            && (forall<j> is_final_match(item_matched(aliases, pred), items, j)
                == is_final_match(spec_matched(aliases, pred), specs, j))
            && forall<k> 0 <= k && k < specs.len()
                ==> item_condition(aliases, items[k]) == condition(aliases, specs[k], ()))]
#[ensures(forall<items: Seq<&Spec<T>>, specs: Seq<Spec<T>>>
    items.len() == specs.len() + 1
        && (forall<k> 0 <= k && k < specs.len() ==> *items[k + 1] == specs[k])
        ==> (forall<j> 0 <= j ==> is_final_match(item_matched(aliases, pred), items, j + 1)
                == is_final_match(spec_matched(aliases, pred), specs, j))
            && (contains(spec_matched(aliases, pred), specs)
                ==> !is_final_match(item_matched(aliases, pred), items, 0))
            && forall<k> 0 <= k && k < specs.len()
                ==> item_condition(aliases, items[k + 1]) == condition(aliases, specs[k], ()))]
pub(super) fn spec_items_lemma<T>(aliases: Aliases, pred: Pred<T>) {}

/// If `find_item` finds no match in items that start with `ALL`, then some later item matches
/// (and it is that match which excludes the identifier).
#[logic]
#[ensures(forall<items: Seq<&Spec<T>>>
    #[trigger(find_item_inv(aliases, pred, items, None))]
    items.len() > 0 && *items[0] == Qualified::Allow(Meta::All)
        && find_item_inv_exists(aliases, pred, items) && find_item_inv(aliases, pred, items, None)
        ==> exists<j> 1 <= j && j < items.len() && item_matched(aliases, pred)[items[j]])]
pub(super) fn prepend_all_lemma<T>(aliases: Aliases, pred: Pred<T>) {}

/// What an exhausted `once(x).chain(slice)` has produced: `x`, followed by (references to) all
/// the elements of the slice.
#[logic(prophetic)]
#[ensures(forall<x: &'a A, once: Once<&'a A>, slice: Iter<'a, A>, chain: Chain<Once<&'a A>, Iter<'a, A>>,
        produced: Seq<&'a A>, done: &mut Chain<Once<&'a A>, Iter<'a, A>>>
    once@ == Some(x) && chain.iter_a() == Some(once) && chain.iter_b() == Some(slice)
        && chain.produces(produced, *done) && done.completed()
        ==> produced.len() == slice@@.len() + 1 && produced[0] == x
            && forall<k> 0 <= k && k < slice@@.len() ==> *produced[k + 1] == slice@@[k])]
pub(super) fn once_chain_lemma<'a, A>() {}

/// `aliases` only records aliases among the first `n` alias definitions in `table`.
#[logic(open(super))]
pub(super) fn only_recorded_from<T>(aliases: Aliases, table: Seq<Def<T>>, n: Int) -> bool {
    pearlite! {
        forall<name: Seq<char>> aliases.contains(&name)
            ==> exists<k> 0 <= k && k < n && table[k].0@ == name
    }
}

/// The loop invariant of `get_aliases` after processing the first `n` alias definitions.
#[logic(open(super))]
#[ensures(result ==> forall<k> 0 <= k && k < n ==> alias_recorded(aliases, pred, table[k]))]
pub(super) fn get_aliases_inv<T>(
    aliases: Aliases,
    pred: Pred<T>,
    table: Seq<Def<T>>,
    n: Int,
) -> bool {
    pearlite! {
        (forall<k> n <= k && k < table.len() ==> !aliases.contains(&table[k].0@))
            && forall<k> 0 <= k && k < n ==> alias_recorded_at(aliases, pred, table[k])
    }
}

/// One step of the loop in `get_aliases`: if the identifier is a member of the `n`th alias,
/// recording whether it is included (`true`) or excluded (`false`) preserves the invariant; and
/// if it is not a member, the alias table needs no update.
#[logic]
#[requires(unique_names(table) && topologically_sorted(table))]
#[requires(0 <= n && n < table.len())]
#[requires(get_aliases_inv(aliases, pred, table, n))]
#[ensures(forall<included: bool>
    contains(spec_matched(aliases, pred), table[n].1@)
        && (forall<j> is_final_match(spec_matched(aliases, pred), table[n].1@, j)
            ==> included == (condition(aliases, table[n].1@[j], ()) == Some(())))
        ==> get_aliases_inv(aliases.add(table[n].0@, included), pred, table, n + 1))]
#[ensures(!contains(spec_matched(aliases, pred), table[n].1@)
    ==> get_aliases_inv(aliases, pred, table, n + 1))]
pub(super) fn get_aliases_step<T>(aliases: Aliases, pred: Pred<T>, table: Seq<Def<T>>, n: Int) {}

/// `table[i]` is the first alias definition with the name `name`.
#[logic(open(super))]
pub(super) fn first_def<T>(table: Seq<Def<T>>, name: Seq<char>, i: Int) -> bool {
    pearlite! {
        0 <= i && i < table.len() && table[i].0@ == name
            && forall<j> 0 <= j && j < i ==> table[j].0@ != name
    }
}

/// `spec` refers to the alias whose first definition is `table[d]`.
#[logic(open(super))]
pub(super) fn depends_on<T>(table: Seq<Def<T>>, spec: Spec<T>, d: Int) -> bool {
    pearlite! {
        match who(spec) {
            Meta::Alias(name) => first_def(table, name@, d),
            _ => false,
        }
    }
}

/// The alias definitions in `defs`, in the order given by `order`. (For a `VecOrd`, this is
/// [`ordered`].)
#[logic(open(super))]
pub(super) fn ordered_of<T>(order: Seq<usize>, defs: Seq<Def<T>>) -> Seq<Def<T>> {
    pearlite! { Seq::create(order.len(), |i| defs[order[i]@]) }
}

/// The state of the depth-first search in `sanitize_alias_table`: it has visited (`seen`) and
/// finished (`order`) only first definitions of aliases, and each of them at most once.
#[logic(open(super))]
pub(super) fn dfs_state<T>(table: Seq<Def<T>>, seen: FSet<Int>, order: Seq<usize>) -> bool {
    pearlite! {
        (forall<x> seen.contains(&x) ==> 0 <= x && x < table.len() && first_def(table, table[x].0@, x))
            && (forall<k> 0 <= k && k < order.len() ==> seen.contains(&order[k]@))
            && forall<k, l> 0 <= k && k < l && l < order.len() ==> order[k] != order[l]
    }
}

/// Every alias that a finished alias definition refers to was finished before it.
#[logic(open(super))]
pub(super) fn dfs_closed<T>(table: Seq<Def<T>>, order: Seq<usize>) -> bool {
    pearlite! {
        forall<m, k, d> 0 <= m && m < order.len() && 0 <= order[m]@ && order[m]@ < table.len()
            && 0 <= k && k < table[order[m]@].1@.len()
            && depends_on(table, table[order[m]@].1@[k], d)
            ==> exists<p> 0 <= p && p < m && order[p]@ == d
    }
}

/// Finishing the visit of `pos`, i.e. appending it to `order`, preserves the state of the
/// depth-first search; and if everything that `pos` refers to was finished, `order` stays closed.
#[logic]
#[requires(dfs_state(table, seen, order))]
#[requires(0 <= pos@ && pos@ < table.len() && seen.contains(&pos@))]
#[requires(forall<k> 0 <= k && k < order.len() ==> order[k] != pos)]
#[ensures(dfs_state(table, seen, order.snoc(pos)))]
#[ensures(dfs_closed(table, order)
    && (forall<k, d> 0 <= k && k < table[pos@].1@.len() && depends_on(table, table[pos@].1@[k], d)
        ==> exists<p> 0 <= p && p < order.len() && order[p]@ == d)
    ==> dfs_closed(table, order.snoc(pos)))]
pub(super) fn dfs_finish<T>(table: Seq<Def<T>>, seen: FSet<Int>, order: Seq<usize>, pos: usize) {
    proof_assert!(forall<m> 0 <= m && m < order.len() ==> order.snoc(pos)[m] == order[m]);
    proof_assert!(order.snoc(pos)[order.len()] == pos);
}

/// What the depth-first search guarantees about its result.
#[logic]
#[requires(dfs_state(table, seen, order))]
#[ensures(forall<k> 0 <= k && k < order.len() ==> order[k]@ < table.len())]
#[ensures(unique_names(ordered_of(order, table)))]
#[ensures(dfs_closed(table, order) ==> topologically_sorted(ordered_of(order, table)))]
pub(super) fn dfs_result<T>(table: Seq<Def<T>>, seen: FSet<Int>, order: Seq<usize>) {}

/// The closure has no precondition (as for `Iterator::filter` in `creusot-std`).
#[logic(open(super), prophetic)]
pub(super) fn closure_no_precondition<A, F: FnMut(A) -> bool>(f: F) -> bool {
    pearlite! { forall<g: F, a: A> f.hist_inv(g) && inv(g) && inv(a) ==> g.precondition((a,)) }
}

/// The closure has no state that changes (as for `Iterator::filter` in `creusot-std`).
#[logic(open(super), prophetic)]
pub(super) fn closure_immutable<A, F: FnMut(A) -> bool>(f: F) -> bool {
    pearlite! { forall<g: F, h: F> f.hist_inv(g) && g.hist_inv(h) ==> g == h }
}

/// The closure is deterministic (as for `Iterator::filter` in `creusot-std`).
#[logic(open(super), prophetic)]
pub(super) fn closure_precise<A, F: FnMut(A) -> bool>(_f: F) -> bool {
    pearlite! {
        forall<g: F, h: F, a: A>
            !(g.postcondition_mut((a,), h, true) && g.postcondition_mut((a,), h, false))
    }
}

extern_spec! {
    impl<K: Eq + Hash + DeepModel, V, S: BuildHasher, A: Allocator> HashMap<K, V, S, A> {
        #[ensures(result == self@.contains(&k.deep_model()))]
        fn contains_key<Q: ?Sized + Eq + Hash + DeepModel<DeepModelTy = K::DeepModelTy>>(&self, k: &Q) -> bool
        where
            K: Borrow<Q>;

        #[ensures((^self)@ == (*self)@.add(k.deep_model(), v))]
        #[ensures(result == (*self)@.lookup(k.deep_model()))]
        fn insert(&mut self, k: K, v: V) -> Option<V>;
    }

    impl<K: DeepModel, V> HashMap<K, V> {
        #[ensures(result@ == FMap::empty())]
        fn new() -> HashMap<K, V>;
    }

    impl<'a, K, Q: ?Sized, V, S, A: Allocator> std::ops::Index<&'a Q> for HashMap<K, V, S, A>
    where
        K: Eq + Hash + Borrow<Q> + DeepModel,
        Q: Eq + Hash + DeepModel<DeepModelTy = K::DeepModelTy>,
        S: BuildHasher,
    {
        #[requires(self@.contains(&key.deep_model()))]
        #[ensures(self@.lookup(key.deep_model()) == Some(*result))]
        fn index(&self, key: &'a Q) -> &'a V;
    }

    impl Clone for String {
        #[ensures(result@ == self@)]
        fn clone(&self) -> String;
    }

    impl<T: Eq + Hash + DeepModel, S: BuildHasher, A: Allocator> HashSet<T, S, A> {
        #[ensures(result == !(*self)@.contains(&value.deep_model()))]
        #[ensures((^self)@ == (*self)@.add(value.deep_model()))]
        fn insert(&mut self, value: T) -> bool;
    }

    impl<T: DeepModel> HashSet<T> {
        #[ensures(result@ == FSet::empty())]
        fn new() -> HashSet<T>;
    }

    impl<T> [T] {
        #[ensures(result == exists<i> 0 <= i && i < self@.len() && self@[i].deep_model() == x.deep_model())]
        fn contains(&self, x: &T) -> bool
        where
            T: PartialEq + DeepModel;
    }

    mod core {
        mod iter {
            trait Iterator: IteratorSpec {
                // Only for closures without precondition or side effects.
                #[requires(closure_no_precondition(predicate))]
                #[requires(closure_immutable(predicate))]
                #[requires(closure_precise(predicate))]
                #[ensures(match result {
                    Some(n) => exists<s: Seq<Self::Item>>
                        (*self).produces(s, ^self) && s.len() == n@ + 1
                            && predicate.postcondition_mut((s[n@],), predicate, true)
                            && forall<k> 0 <= k && k < n@
                                ==> predicate.postcondition_mut((s[k],), predicate, false),
                    None => exists<s: Seq<Self::Item>, done: &mut Self>
                        (*self).produces(s, *done) && done.completed() && ^done == ^self
                            && forall<k> 0 <= k && k < s.len()
                                ==> predicate.postcondition_mut((s[k],), predicate, false),
                })]
                fn position<P: FnMut(Self::Item) -> bool>(&mut self, predicate: P) -> Option<usize>
                where
                    Self: Sized;
            }
        }
    }
}
