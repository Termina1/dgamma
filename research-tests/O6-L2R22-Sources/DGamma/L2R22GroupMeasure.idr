module DGamma.L2R22GroupMeasure

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R21Group
import Data.Bool
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume an observed list guard before reducing the filter. Keeping the
||| test opaque here avoids reducing its delayed right operand in the proof.
export
0 filterObservedHead : {a : Type} -> (test : a -> Bool) -> (head : a) -> (tail : List a) ->
  (observed : Bool) -> (0 known : test head = observed) ->
  filter test (head :: tail) = (if observed then head :: filter test tail else filter test tail)
filterObservedHead test head tail False known = rewrite known in Refl
filterObservedHead test head tail True known = rewrite known in Refl

||| Both head tests are consumed separately, before the next test reduces.
export
0 filterObservedTwo : {a : Type} -> (test : a -> Bool) -> (first, second : a) ->
  (observedFirst, observedSecond : Bool) ->
  (0 firstKnown : test first = observedFirst) -> (0 secondKnown : test second = observedSecond) ->
  filter test [first, second] =
    ((if observedFirst then [first] else []) ++ (if observedSecond then [second] else []))
filterObservedTwo test first second False False firstKnown secondKnown =
  trans (filterObservedHead test first [second] False firstKnown) (filterObservedHead test second [] False secondKnown)
filterObservedTwo test first second False True firstKnown secondKnown =
  trans (filterObservedHead test first [second] False firstKnown) (filterObservedHead test second [] True secondKnown)
filterObservedTwo test first second True False firstKnown secondKnown =
  trans (filterObservedHead test first [second] True firstKnown) (cong (first ::) (filterObservedHead test second [] False secondKnown))
filterObservedTwo test first second True True firstKnown secondKnown =
  trans (filterObservedHead test first [second] True firstKnown) (cong (first ::) (filterObservedHead test second [] True secondKnown))

||| The rank filters include the DIFFERENT-anchor lower bound. On this whole
||| catalog it is empty, because the only earlier position shares the cut.
export
0 orderedRankFilters : {a : Type} -> (pos : a -> Nat) -> (anchor : Nat -> Maybe Nat) ->
  (first, second : a) -> (cut : Nat) ->
  (0 order : LT (pos first) (pos second)) ->
  (0 firstCut : anchor (pos first) = Just cut) -> (0 secondCut : anchor (pos second) = Just cut) ->
  (filter (\e => pos e < pos first && anchor (pos e) == anchor (pos first)) [first, second] = [],
   filter (\e => pos e < pos first && not (anchor (pos e) == anchor (pos first))) [first, second] = [],
   filter (\e => pos e < pos second && anchor (pos e) == anchor (pos second)) [first, second] = [first],
   filter (\e => pos e < pos second && not (anchor (pos e) == anchor (pos second))) [first, second] = [])
orderedRankFilters pos anchor first second cut order firstCut secondCut =
  case groupNatComparisons (pos first) (pos second) order of
    (_, _, _, _, earlier, notLater, notFirst, notSecond, _, _, _, _) =>
      (filterObservedTwo _ first second False False (skip notFirst) (skip notLater),
       filterObservedTwo _ first second False False (skip notFirst) (skip notLater),
       filterObservedTwo _ first second True False (takeSame earlier same) (skip notSecond),
       filterObservedTwo _ first second False False (takeDifferent earlier same) (skip notSecond))
  where
    0 skip : {guard, next : Bool} -> (0 no : guard = False) -> (guard && next) = False
    skip Refl = Refl
    0 takeSame : {guard, next : Bool} -> (0 yes : guard = True) -> (0 yesNext : next = True) -> (guard && next) = True
    takeSame Refl Refl = Refl
    0 takeDifferent : {guard, next : Bool} -> (0 yes : guard = True) -> (0 yesNext : next = True) -> (guard && not next) = False
    takeDifferent Refl Refl = Refl
    0 sameNat : (n : Nat) -> (n == n) = True
    sameNat Z = Refl
    sameNat (S n) = sameNat n
    0 same : (anchor (pos first) == anchor (pos second)) = True
    same = rewrite firstCut in rewrite secondCut in sameNat cut

||| Consume the catalog-filter observations via congruence of the old
||| maximum, without rewriting inside a delayed, partially reduced guard.
export
0 targetFromObservedRanks : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (ordinal, cut : Nat) -> (same : List (RootCatalogEntry name key world error value)) ->
  (0 anchored : anchorOf nameEq keyEq trail ordinal = Just cut) ->
  (0 rank : filter (\e => catalogOrdinal e < ordinal && anchorOf nameEq keyEq trail (catalogOrdinal e) == anchorOf nameEq keyEq trail ordinal)
    (scanRootCatalog 0 trail) = same) ->
  (0 noBlocker : filter (\e => catalogOrdinal e < ordinal && not (anchorOf nameEq keyEq trail (catalogOrdinal e) == anchorOf nameEq keyEq trail ordinal))
    (scanRootCatalog 0 trail) = []) ->
  targetPosition nameEq keyEq trail ordinal = cut + length same
targetFromObservedRanks nameEq keyEq trail ordinal cut same anchored rank noBlocker =
  trans (cong (\candidates => max (fromMaybe 0 (anchorOf nameEq keyEq trail ordinal) + length candidates)
    (fromMaybe 0 (lastReleaseCut (map catalogOrdinal (filter
      (\e => catalogOrdinal e < ordinal && not (anchorOf nameEq keyEq trail (catalogOrdinal e) == anchorOf nameEq keyEq trail ordinal))
      (scanRootCatalog 0 trail)))))) rank)
  (trans (cong (\blocked => max (fromMaybe 0 (anchorOf nameEq keyEq trail ordinal) + length same)
    (fromMaybe 0 (lastReleaseCut (map catalogOrdinal blocked)))) noBlocker)
    (trans (cong (\observed => max (fromMaybe 0 observed + length same) Z) anchored) (maxRightZero (cut + length same))))
  where
    0 maxRightZero : (n : Nat) -> max n Z = n
    maxRightZero Z = Refl
    maxRightZero (S n) = Refl

||| Change the list under an opaque predicate, not occurrences of the
||| catalog underneath the predicate's anchor lookups.
export
0 filterOverCatalog : {a : Type} -> (test : a -> Bool) ->
  {actual, observed, selected : List a} -> (0 catalog : actual = observed) ->
  (0 kept : filter test observed = selected) -> filter test actual = selected
filterOverCatalog test catalog kept = trans (cong (filter test) catalog) kept

||| Consume the actual anchor observation before evaluating old distance.
export
0 distanceFromAssignedTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (position, cut, target : Nat) ->
  (0 anchored : anchorOf nameEq keyEq trail position = Just cut) ->
  (0 ordinalTarget : targetPosition nameEq keyEq trail position = target) ->
  rootDistance nameEq keyEq trail position = minus position target
distanceFromAssignedTarget nameEq keyEq trail position cut target anchored ordinalTarget =
  rewrite anchored in cong (minus position) ordinalTarget

||| Exact scalar and both coordinates from native first-at-cut rank and a
||| finite physical delay. No scalar claim is made for arbitrary passages.
export
0 groupDistancesAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (seed, later : RootCatalogEntry name key world error value) -> (cut, delay : Nat) ->
  (0 actual : GroupForcing name key world error value nameEq keyEq trail seed later cut) ->
  (0 seedAt : catalogOrdinal seed = cut) -> (0 lateAt : catalogOrdinal later = delay + S cut) ->
  (rootDistance nameEq keyEq trail (catalogOrdinal seed) = 0,
   rootDistance nameEq keyEq trail (catalogOrdinal later) = delay,
   totalDistance nameEq keyEq trail = delay)
groupDistancesAtCut {name} {key} {world} {error} {value}
  nameEq keyEq trail seed later cut delay (MkGroupForcing catalog order firstAnchor nextAnchor _ _) seedAt lateAt =
  case orderedRankFilters catalogOrdinal (anchorOf nameEq keyEq trail) seed later cut order firstAnchor nextAnchor of
    (seedRank, seedBlock, nextRank, nextBlock) => distances
      (trans (targetFromObservedRanks nameEq keyEq trail (catalogOrdinal seed) cut [] firstAnchor
        (filterOverCatalog (sameAt (catalogOrdinal seed)) catalog seedRank)
        (filterOverCatalog (differentAt (catalogOrdinal seed)) catalog seedBlock)) (plusZeroRightNeutral cut))
      (trans (targetFromObservedRanks nameEq keyEq trail (catalogOrdinal later) cut [seed] nextAnchor
        (filterOverCatalog (sameAt (catalogOrdinal later)) catalog nextRank)
        (filterOverCatalog (differentAt (catalogOrdinal later)) catalog nextBlock))
        (trans (sym (plusSuccRightSucc cut Z)) (cong S (plusZeroRightNeutral cut))))
  where
    0 sameAt : Nat -> RootCatalogEntry name key world error value -> Bool
    sameAt at e = catalogOrdinal e < at && anchorOf nameEq keyEq trail (catalogOrdinal e) == anchorOf nameEq keyEq trail at
    0 differentAt : Nat -> RootCatalogEntry name key world error value -> Bool
    differentAt at e = catalogOrdinal e < at && not (anchorOf nameEq keyEq trail (catalogOrdinal e) == anchorOf nameEq keyEq trail at)
    0 combined : (0 seedDistance : rootDistance nameEq keyEq trail (catalogOrdinal seed) = 0) ->
      (0 laterDistance : rootDistance nameEq keyEq trail (catalogOrdinal later) = delay) -> totalDistance nameEq keyEq trail = delay
    combined seedDistance laterDistance =
      trans (cong (\entries => sum (map (\entry => rootDistance nameEq keyEq trail (catalogOrdinal entry)) entries)) catalog)
        (cong2 (+) seedDistance laterDistance)
    0 distances : (0 seedTarget : targetPosition nameEq keyEq trail (catalogOrdinal seed) = cut) ->
      (0 laterTarget : targetPosition nameEq keyEq trail (catalogOrdinal later) = S cut) ->
      (rootDistance nameEq keyEq trail (catalogOrdinal seed) = 0,
       rootDistance nameEq keyEq trail (catalogOrdinal later) = delay,
       totalDistance nameEq keyEq trail = delay)
    distances seedTarget laterTarget = (left, right, combined left right)
      where
        0 left : rootDistance nameEq keyEq trail (catalogOrdinal seed) = 0
        left = trans (distanceFromAssignedTarget nameEq keyEq trail (catalogOrdinal seed) cut cut firstAnchor seedTarget)
          (trans (cong (\at => minus at cut) seedAt) (sym (minusZeroN cut)))
        0 right : rootDistance nameEq keyEq trail (catalogOrdinal later) = delay
        right = trans (distanceFromAssignedTarget nameEq keyEq trail (catalogOrdinal later) cut (S cut) nextAnchor laterTarget)
          (trans (cong (\at => minus at (S cut)) (trans lateAt (plusCommutative delay (S cut)))) (minusPlus (S cut)))
