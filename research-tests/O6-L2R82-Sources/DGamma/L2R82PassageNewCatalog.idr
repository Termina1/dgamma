module DGamma.L2R82PassageNewCatalog

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R18NativePassage
import DGamma.L2R82CatalogAtTwoEdges
import DGamma.L2R82CatalogNonBirth
import DGamma.L2R82PassageTailCatalog

%default total
%unbound_implicits off

||| The early birth has the same physical catalog rank. The remainder is
||| represented by the old tail scan, justified by the passage's word law.
export
0 passageNewCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (passage : NativeRootPassage name key world error value old new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  scanRootCatalog 0 right = scanRootCatalog 0 base ++
    MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage) ::
      scanRootCatalog (S (S (transitionCount (passagePrefix passage)))) (passageOldTailTrail passage)
passageNewCatalog {name} {key} {world} {error} {value} ne ke passage base right skip =
  trans (catalogAtTwoEdges ne ke (passageComponent passage) base (passageNewRoot passage) (passageNewCross passage)
      (passageNewTailTrail passage) right (passageNewSplit passage))
    (cong (scanRootCatalog 0 base ++) reducePair)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 afterPair : List (RootCatalogEntry name key world error value)
    afterPair = scanRootCatalog (S (S cut)) (passageNewTailTrail passage)

    0 reducePair : rootCatalogStep cut (transitionAction (passageNewRoot passage))
        (rootCatalogStep (S cut) (transitionAction (passageNewCross passage)) afterPair) =
      MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage) ::
        scanRootCatalog (S (S cut)) (passageOldTailTrail passage)
    reducePair = rewrite passageNewRootAction passage in rewrite passageNewCrossAction passage in
      cong (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage) ::)
        (trans (catalogNonBirth (passageCrossed passage) (S cut) afterPair skip) (sym (passageTailCatalog passage (S (S cut)))))
