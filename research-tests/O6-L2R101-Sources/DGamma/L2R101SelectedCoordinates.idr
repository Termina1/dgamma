module DGamma.L2R101SelectedCoordinates

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R74QuietExtension
import DGamma.L2R74TargetAtJoinedRoot
import DGamma.L2R74TargetRows
import DGamma.L2R88QuietInventoryAnchor
import DGamma.L2R101RelocatedAnchorAtRank
import DGamma.L2R101SelectedAtSpliceRank

%default total
%unbound_implicits off

||| Follow the old and reached selected entries at the same rank. Their
||| anchor and their complete target agree; the physical upper cuts differ.
export
0 selectedCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first mid} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (moving : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 oldQuiet : QuietExtension ne ke past old) -> (0 newQuiet : QuietExtension ne ke past new) ->
  (later : List (RootCatalogEntry name key world error value)) ->
  (0 oldSplit : scanRootCatalog 0 left = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + 5) root moving :: later) ->
  (0 newSplit : scanRootCatalog 0 right = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past) root moving :: later) ->
  (anchorOf ne ke left (transitionCount past + 5) = anchorOf ne ke right (transitionCount past),
   targetPosition ne ke left (transitionCount past + 5) = targetPosition ne ke right (transitionCount past))
selectedCoordinates {name} {key} {world} {error} {value} {past} ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit =
  (anchorEq, trans (targetAtJoinedRoot oldQuiet base left oldRow later oldSplit)
    (trans (cong (\seen => targetRows (anchorOf ne ke base) seen prior) anchorEq)
      (sym (targetAtJoinedRoot newQuiet base right newRow later newSplit))))
  where
    0 prior : List (RootCatalogEntry name key world error value)
    prior = scanRootCatalog 0 base

    0 oldRow : RootCatalogEntry name key world error value
    oldRow = MkRootCatalogEntry (transitionCount past + 5) root moving

    0 newRow : RootCatalogEntry name key world error value
    newRow = MkRootCatalogEntry (transitionCount past) root moving

    0 anchorEq : anchorOf ne ke left (transitionCount past + 5) = anchorOf ne ke right (transitionCount past)
    anchorEq = trans (quietInventoryAnchor oldQuiet base left (transitionCount past + 5))
      (trans (sym (relocatedAnchorAtRank ne ke root moving base left right later oldSplit newSplit (length prior) oldRow newRow
        (trans (cong (\rows => head' (drop (length prior) rows)) oldSplit) (selectedAtSpliceRank prior oldRow later))
        (trans (cong (\rows => head' (drop (length prior) rows)) newSplit) (selectedAtSpliceRank prior newRow later))))
        (sym (quietInventoryAnchor newQuiet base right (transitionCount past))))
