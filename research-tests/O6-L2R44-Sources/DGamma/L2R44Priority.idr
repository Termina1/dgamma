module DGamma.L2R44Priority

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import DGamma.L2R42NormalWord
import DGamma.L2R42PhaseTriple

%default total
%unbound_implicits off

||| Inspect each actor in the supplied search order. Successful payloads
||| are indexed by the very actor passed to the source probe.
public export
firstSupported : {payload : Nat -> Type} -> ((actor : Nat) -> Maybe (payload actor)) ->
  List Nat -> Maybe (DPair Nat payload)
firstSupported probe [] = Nothing
firstSupported probe (head :: tail) = case probe head of
  Nothing => firstSupported probe tail
  Just support => Just (head ** support)

||| A returned actor really occurred in the search word. This theorem
||| reads the observed probe at each visited head, not an assumed hit.
export
0 firstSupportedMember : {payload : Nat -> Type} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (word : List Nat) ->
  (hit : DPair Nat payload) -> (0 success : firstSupported probe word = Just hit) -> Elem (fst hit) word
firstSupportedMember probe [] hit Refl impossible
firstSupportedMember {payload} probe (head :: tail) hit success = atHead (probe head) Refl
  where
    0 atHead : (seen : Maybe (payload head)) -> (0 tested : probe head = seen) -> Elem (fst hit) (head :: tail)
    atHead Nothing tested = There (firstSupportedMember probe tail hit (trans (sym (rewrite tested in Refl)) success))
    atHead (Just support) tested = case trans (sym (rewrite tested in Refl)) success of
      Refl => Here

||| An available payload anywhere in the finite word makes the actual
||| search return Just, though an earlier supported actor may win.
export
0 firstSupportedComplete : {payload : Nat -> Type} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (word : List Nat) -> (actor : Nat) ->
  (0 member : Elem actor word) -> (0 exists : IsJust (probe actor)) -> IsJust (firstSupported probe word)
firstSupportedComplete probe [] actor member exists = absurd member
firstSupportedComplete {payload} probe (head :: tail) actor member exists = atHead (probe head) Refl actor member exists
  where
    0 atHead : (seen : Maybe (payload head)) -> (0 tested : probe head = seen) ->
      (query : Nat) -> (0 present : Elem query (head :: tail)) -> (0 supported : IsJust (probe query)) ->
      IsJust (firstSupported probe (head :: tail))
    atHead (Just _) tested _ _ _ = rewrite tested in ItIsJust
    atHead Nothing tested _ Here supported = absurd (replace {p = IsJust} tested supported)
    atHead Nothing tested query (There later) supported = rewrite tested in firstSupportedComplete probe tail query later supported

||| With two-way membership and distinctness, independently ranking the
||| input words computes the same physical list of actor identifiers.
export
0 rankedSourceWordsAgree : (left, right : List Nat) ->
  (0 uniqueL : DistinctReleaseWord left) -> (0 uniqueR : DistinctReleaseWord right) ->
  (0 intoRight : (actor : Nat) -> (0 present : Elem actor left) -> Elem actor right) ->
  (0 intoLeft : (actor : Nat) -> (0 present : Elem actor right) -> Elem actor left) ->
  rankedActors (rankReleaseWord left) = rankedActors (rankReleaseWord right)
rankedSourceWordsAgree left right uniqueL uniqueR intoRight intoLeft =
  rankedDistinctUnique (rankedActors (rankReleaseWord left)) (rankedActors (rankReleaseWord right))
    (rankedWitness (rankReleaseWord left)) (rankedWitness (rankReleaseWord right))
    (orderPreservesDistinct (rankProgram (rankReleaseWord left)) uniqueL)
    (orderPreservesDistinct (rankProgram (rankReleaseWord right)) uniqueR)
    (\actor, present => returnedOrderMember (rankProgram (rankReleaseWord right))
      (intoRight actor (originalOrderMember (rankProgram (rankReleaseWord left)) present)))
    (\actor, present => returnedOrderMember (rankProgram (rankReleaseWord left))
      (intoLeft actor (originalOrderMember (rankProgram (rankReleaseWord right)) present)))

||| Attach original membership to an observed successful ranked scan.
||| No extra lookup is made and no caller member proof selects the hit.
public export
markRankedSupport : {payload : Nat -> Type} -> {word : List Nat} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (ranked : RankedRelease word) ->
  (seen : Maybe (DPair Nat payload)) -> (0 tested : firstSupported probe (rankedActors ranked) = seen) ->
  Maybe (Subset (DPair Nat payload) (\hit => Elem (fst hit) word))
markRankedSupport probe ranked Nothing tested = Nothing
markRankedSupport probe ranked (Just hit) tested = Just (Element hit
  (originalOrderMember (rankProgram ranked) (firstSupportedMember probe (rankedActors ranked) hit tested)))

||| The list order used for selection is the computed Nat rank, not the
||| input enumeration. The membership certificate still refers to input.
public export
rankedFirstSupported : {payload : Nat -> Type} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (word : List Nat) ->
  Maybe (Subset (DPair Nat payload) (\hit => Elem (fst hit) word))
rankedFirstSupported probe word = markRankedSupport probe (rankReleaseWord word)
  (firstSupported probe (rankedActors (rankReleaseWord word))) Refl

||| Forgetting the membership certificate reads back the observed scan.
export
0 markRankedValue : {payload : Nat -> Type} -> {word : List Nat} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (ranked : RankedRelease word) ->
  (seen : Maybe (DPair Nat payload)) -> (0 tested : firstSupported probe (rankedActors ranked) = seen) ->
  map (\(Element hit _) => hit) (markRankedSupport probe ranked seen tested) = seen
markRankedValue probe ranked Nothing tested = Refl
markRankedValue probe ranked (Just hit) tested = Refl

||| Readback of the actual ordered scan, ignoring only erased membership.
export
0 rankedSupportValue : {payload : Nat -> Type} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (word : List Nat) ->
  map (\(Element hit _) => hit) (rankedFirstSupported probe word) =
  firstSupported probe (rankedActors (rankReleaseWord word))
rankedSupportValue probe word = markRankedValue probe (rankReleaseWord word) _ Refl

||| The same source probe sees exactly the same ordered word. Both
||| selected payloads are thereby determined, including Nothing.
export
0 rankedSupportAgrees : {payload : Nat -> Type} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (left, right : List Nat) ->
  (0 uniqueL : DistinctReleaseWord left) -> (0 uniqueR : DistinctReleaseWord right) ->
  (0 intoRight : (actor : Nat) -> (0 present : Elem actor left) -> Elem actor right) ->
  (0 intoLeft : (actor : Nat) -> (0 present : Elem actor right) -> Elem actor left) ->
  the (Maybe (DPair Nat payload)) (map (\(Element hit _) => hit) (rankedFirstSupported probe left)) =
  map (\(Element hit _) => hit) (rankedFirstSupported probe right)
rankedSupportAgrees probe left right uniqueL uniqueR intoRight intoLeft =
  trans (rankedSupportValue probe left)
    (trans (cong (firstSupported probe) (rankedSourceWordsAgree left right uniqueL uniqueR intoRight intoLeft))
      (sym (rankedSupportValue probe right)))

||| Completeness of the returned option with original membership attached.
export
0 rankedSupportComplete : {payload : Nat -> Type} ->
  (probe : (actor : Nat) -> Maybe (payload actor)) -> (word : List Nat) -> (actor : Nat) ->
  (0 present : Elem actor word) -> (0 supported : IsJust (probe actor)) -> IsJust (rankedFirstSupported probe word)
rankedSupportComplete {payload} probe word actor present supported =
  keep (rankedFirstSupported probe word) Refl
  where
    0 keep : (seen : Maybe (Subset (DPair Nat payload) (\hit => Elem (fst hit) word))) ->
      (0 found : rankedFirstSupported probe word = seen) -> IsJust (rankedFirstSupported probe word)
    keep Nothing found = absurd (replace {p = IsJust}
      (trans (sym (rankedSupportValue probe word)) (cong (map (\(Element hit _) => hit)) found))
      (firstSupportedComplete probe (rankedActors (rankReleaseWord word)) actor
        (returnedOrderMember (rankProgram (rankReleaseWord word)) present) supported))
    keep (Just _) found = replace {p = IsJust} (sym found) ItIsJust
