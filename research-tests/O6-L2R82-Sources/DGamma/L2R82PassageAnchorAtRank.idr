module DGamma.L2R82PassageAnchorAtRank

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R18NativePassage
import DGamma.L2R23GroupRanks
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R82PassageOldCatalog
import DGamma.L2R82PassageNewCatalog
import DGamma.L2R82QuietMovedBounded
import DGamma.L2R82CatalogThroughRank
import DGamma.L2R82ConcatThroughSplice

%default total
%unbound_implicits off

||| Preserve the whole ordered input of lastReleaseCut at any actual
||| corresponding query rank. This includes inherited (not just own)
||| release contributions and does not infer a phase or an attachment.
export
0 passageAnchorAtRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) -> (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (slot : Nat) -> (early, late : RootCatalogEntry name key world error value) ->
  (0 atEarly : head' (drop slot (scanRootCatalog 0 right)) = Just early) ->
  (0 atLate : head' (drop slot (scanRootCatalog 0 left)) = Just late) ->
  (concatMap (\entry => scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) right)
      (filter (\entry => catalogOrdinal entry <= catalogOrdinal early) (scanRootCatalog 0 right)) =
   concatMap (\entry => scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) left)
      (filter (\entry => catalogOrdinal entry <= catalogOrdinal late) (scanRootCatalog 0 left)),
   anchorOf ne ke right (catalogOrdinal early) = anchorOf ne ke left (catalogOrdinal late))
passageAnchorAtRank {name} {key} {world} {error} {value} {ne} {ke} passage oldQuiet newQuiet base left right skip slot early late atEarly atLate =
  (orderedHits, cong lastReleaseCut orderedHits)
  where
    scanEarly : RootCatalogEntry name key world error value -> List Nat
    scanEarly entry = scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) right

    scanLate : RootCatalogEntry name key world error value -> List Nat
    scanLate entry = scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) left

    0 commonSeed : (entry : RootCatalogEntry name key world error value) -> scanEarly entry = scanLate entry
    commonSeed entry = trans (quietPrefixReleaseScan newQuiet base right (catalogComponent entry) 0 (catalogOrdinal entry))
      (sym (quietPrefixReleaseScan oldQuiet base left (catalogComponent entry) 0 (catalogOrdinal entry)))

    0 orderedHits : concatMap scanEarly (filter (\entry => catalogOrdinal entry <= catalogOrdinal early) (scanRootCatalog 0 right)) =
      concatMap scanLate (filter (\entry => catalogOrdinal entry <= catalogOrdinal late) (scanRootCatalog 0 left))
    orderedHits = trans (cong (concatMap scanEarly) (trans (catalogThroughRank (nativeSlotOrder 0 right) slot early atEarly)
        (cong (take (S slot)) (passageNewCatalog ne ke passage base right skip))))
      (trans (concatThroughSplice scanEarly scanLate (scanRootCatalog 0 base)
        (scanRootCatalog (S (S cut)) (passageOldTailTrail passage))
        (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))
        (MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage)) (S slot)
        commonSeed (quietMovedBounded oldQuiet newQuiet base left right (passageComponent passage)))
        (sym (cong (concatMap scanLate) (trans (catalogThroughRank (nativeSlotOrder 0 left) slot late atLate)
          (cong (take (S slot)) (passageOldCatalog ne ke passage base left skip))))))
      where
        0 cut : Nat
        cut = transitionCount (passagePrefix passage)
