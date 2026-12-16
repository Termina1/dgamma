module DGamma.CP5CanonicalSelectedFreshness

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrencePositions
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 readNativeSlotIndex : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {trace : Transitions initial final} -> (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  CanonicalWord ne ke (map label ids) trace -> (i : Nat) -> (action : Action name key value world error) ->
  rawClosingActionAt name key world error value i trace = Just action ->
  (slot : Nat ** at : Elem slot ids ** (label slot = action, memberIndex at = i))
readNativeSlotIndex label [] WordEnd i action Refl impossible
readNativeSlotIndex label (head :: rest) (WordStep _ _ _ _ later) Z action exact = (head ** Here ** (justInjective exact, Refl))
readNativeSlotIndex label (head :: rest) (WordStep _ _ _ _ later) (S i) action exact =
  case readNativeSlotIndex label rest later i action exact of
    (id ** at ** (named, same)) => (id ** There at ** (named, cong S same))

private
0 sameMemberAtIndex : {i, j : Nat} -> {ids : List Nat} -> (atI : Elem i ids) -> (atJ : Elem j ids) ->
  memberIndex atI = memberIndex atJ -> i = j
sameMemberAtIndex Here Here _ = Refl
sameMemberAtIndex Here (There _) Refl impossible
sameMemberAtIndex (There _) Here Refl impossible
sameMemberAtIndex (There i) (There j) same = sameMemberAtIndex i j (cong pred same)

private
0 uniqueMemberIndex : {i : Nat} -> {ids : List Nat} -> UniqueKeys ids -> (atL, atR : Elem i ids) ->
  memberIndex atL = memberIndex atR
uniqueMemberIndex (UniqueCons fresh tail) Here Here = Refl
uniqueMemberIndex (UniqueCons fresh tail) Here (There atR) = void (fresh atR)
uniqueMemberIndex (UniqueCons fresh tail) (There atL) Here = void (fresh atL)
uniqueMemberIndex (UniqueCons fresh tail) (There atL) (There atR) = cong S (uniqueMemberIndex tail atL atR)

private
0 transportedOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  {a, b : Action name key value world error} -> (same : a = b) -> (hit : LocatedActionOccurrence a trace) ->
  locatedActionOrdinal (replace {p = \action => LocatedActionOccurrence action trace} same hit) = locatedActionOrdinal hit
transportedOrdinal Refl hit = Refl

||| Raw freshness depends on complete occurrence coverage, not on physical
||| positions. Pull any two proposed repeats back to the unique source birth
||| using their exact IDs, then use permutation uniqueness on the actual
||| selected word. This includes births eventually removed from the endpoint.
export
0 freshInCheckedOccurrencePermutation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endSource, endSelected : SystemState name key value world error} ->
  {source : Transitions initial endSource} -> {selected : Transitions initial endSelected} ->
  (label : Nat -> Action name key value world error) -> (pool, sourceIDs, selectedIDs : List Nat) -> UniqueKeys pool ->
  Reorders pool sourceIDs -> Reorders pool selectedIDs ->
  CanonicalWord ne ke (map label sourceIDs) source -> CanonicalWord ne ke (map label selectedIDs) selected ->
  UniqueRawNameInsertions name key world error value ne ke source -> UniqueRawNameInsertions name key world error value ne ke selected
freshInCheckedOccurrencePermutation {name} {key} {world} {error} {value} {source} {selected} label pool sourceIDs selectedIDs distinct
    sourceOrder selectedOrder sourceWord selectedWord unique = MkUniqueRawNameInsertions sameBirth
  where
    0 toSource : (id : Nat) -> Elem id selectedIDs -> Elem id sourceIDs
    toSource id present = fst (reordersSameVertices sourceOrder id) (snd (reordersSameVertices selectedOrder id) present)

    0 sourceOrdinal : (id : Nat) -> (present : Elem id selectedIDs) -> (action : Action name key value world error) -> label id = action ->
      (hit : LocatedActionOccurrence action source ** locatedActionOrdinal hit = memberIndex (toSource id present))
    sourceOrdinal id present action same = case locateDecodedID label sourceIDs sourceWord id (toSource id present) of
      (hit ** physical) => (replace {p = \a => LocatedActionOccurrence a source} same hit ** trans (transportedOrdinal same hit) physical)

    0 sameBirth : (actor : name) -> (parentL, parentR : Parent name) -> (componentL, componentR : Component key value world error) ->
      (left : LocatedActionOccurrence (OInsert actor parentL componentL) selected) ->
      (right : LocatedActionOccurrence (OInsert actor parentR componentR) selected) -> locatedActionOrdinal left = locatedActionOrdinal right
    sameBirth actor parentL parentR componentL componentR left right =
      case readNativeSlotIndex label selectedIDs selectedWord (locatedActionOrdinal left) (OInsert actor parentL componentL)
          (rawClosingActionAtLocated name key world error value selected (OInsert actor parentL componentL) left) of
        (idL ** atL ** (labelL, indexL)) => case readNativeSlotIndex label selectedIDs selectedWord (locatedActionOrdinal right) (OInsert actor parentR componentR)
            (rawClosingActionAtLocated name key world error value selected (OInsert actor parentR componentR) right) of
          (idR ** atR ** (labelR, indexR)) => case (sourceOrdinal idL atL (OInsert actor parentL componentL) labelL,
              sourceOrdinal idR atR (OInsert actor parentR componentR) labelR) of
            ((hitL ** siteL), (hitR ** siteR)) => trans (sym indexL) (trans
              (settle atL atR (sameMemberAtIndex (toSource idL atL) (toSource idR atR) (trans (sym siteL)
                (trans (uniqueInsertionPosition unique actor parentL parentR componentL componentR hitL hitR) siteR)))) indexR)
      where
        0 settle : {i, j : Nat} -> (memberL : Elem i selectedIDs) -> (memberR : Elem j selectedIDs) -> i = j -> memberIndex memberL = memberIndex memberR
        settle memberL memberR Refl = uniqueMemberIndex (reordersUnique selectedOrder distinct) memberL memberR
