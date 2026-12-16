module DGamma.L2R101RelocatedAnchorAtRank

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R23GroupRanks
import DGamma.L2R82CatalogThroughRank
import DGamma.L2R82ConcatThroughSplice
import DGamma.L2R88PrefixInventoryAnchor
import DGamma.L2R88PrefixReleaseSaturated

%default total
%unbound_implicits off

||| Strengthen the selected-row argument to any aligned catalog rank.
||| Compare the ordered prefix-scanned release inputs before taking maxima.
export
0 relocatedAnchorAtRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first mid} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (moving : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (later : List (RootCatalogEntry name key world error value)) ->
  (0 oldSplit : scanRootCatalog 0 left = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + 5) root moving :: later) ->
  (0 newSplit : scanRootCatalog 0 right = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past) root moving :: later) ->
  (rank : Nat) -> (oldRow, newRow : RootCatalogEntry name key world error value) ->
  (0 atOld : head' (drop rank (scanRootCatalog 0 left)) = Just oldRow) ->
  (0 atNew : head' (drop rank (scanRootCatalog 0 right)) = Just newRow) ->
  prefixInventoryAnchor ne ke base (scanRootCatalog 0 right) (catalogOrdinal newRow) =
    prefixInventoryAnchor ne ke base (scanRootCatalog 0 left) (catalogOrdinal oldRow)
relocatedAnchorAtRank {name} {key} {world} {error} {value} {past} ne ke root moving base left right later oldSplit newSplit rank oldRow newRow atOld atNew =
  cong lastReleaseCut (trans
    (cong (concatMap scan) (trans (catalogThroughRank (nativeSlotOrder 0 right) rank newRow atNew) (cong (take (S rank)) newSplit)))
    (trans (concatThroughSplice scan scan (scanRootCatalog 0 base) later
      (MkRootCatalogEntry (transitionCount past) root moving) (MkRootCatalogEntry (transitionCount past + 5) root moving)
      (S rank) (\_ => Refl) (sym (prefixReleaseSaturated ne ke moving base 5)))
      (sym (cong (concatMap scan) (trans (catalogThroughRank (nativeSlotOrder 0 left) rank oldRow atOld) (cong (take (S rank)) oldSplit))))))
  where
    scan : RootCatalogEntry name key world error value -> List Nat
    scan row = scanReleaseOrdinals ne ke (catalogComponent row) 0 (catalogOrdinal row) base
