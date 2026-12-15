module DGamma.L2R82PassageOldCatalog

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R18NativePassage
import DGamma.L2R82CatalogAtTwoEdges
import DGamma.L2R82CatalogNonBirth

%default total
%unbound_implicits off

||| The late physical root uses one tape slot after the shared cut but the
||| next catalog rank: the crossed action is not itself a root birth.
export
0 passageOldCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (passage : NativeRootPassage name key world error value old new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  scanRootCatalog 0 left = scanRootCatalog 0 base ++
    MkRootCatalogEntry (S (transitionCount (passagePrefix passage))) (passageRoot passage) (passageComponent passage) ::
      scanRootCatalog (S (S (transitionCount (passagePrefix passage)))) (passageOldTailTrail passage)
passageOldCatalog {name} {key} {world} {error} {value} ne ke passage base left skip =
  trans (catalogAtTwoEdges ne ke (passageComponent passage) base (passageOldCross passage) (passageOldRoot passage)
      (passageOldTailTrail passage) left (passageOldSplit passage))
    (cong (scanRootCatalog 0 base ++) reducePair)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 afterPair : List (RootCatalogEntry name key world error value)
    afterPair = scanRootCatalog (S (S cut)) (passageOldTailTrail passage)

    0 reducePair : rootCatalogStep cut (transitionAction (passageOldCross passage))
        (rootCatalogStep (S cut) (transitionAction (passageOldRoot passage)) afterPair) =
      MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage) :: afterPair
    reducePair = rewrite passageOldCrossAction passage in rewrite passageOldRootAction passage in
      catalogNonBirth (passageCrossed passage) cut
        (MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage) :: afterPair) skip
