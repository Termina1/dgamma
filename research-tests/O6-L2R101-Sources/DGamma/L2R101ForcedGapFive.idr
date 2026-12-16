module DGamma.L2R101ForcedGapFive

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R31CausalAnchor
import DGamma.L2R74AnchoredTargetCap
import DGamma.L2R74QuietExtension
import DGamma.L2R74TargetAtJoinedRoot
import DGamma.L2R74TargetRows
import DGamma.L2R81AnchoredGapDistance
import DGamma.L2R101ForcedSelectedAnchor
import DGamma.L2R101SelectedCoordinates

%default total
%unbound_implicits off

||| The selected original forcing authenticates a shared anchor. The
||| reached target cannot exceed the common cut, so subtraction preserves
||| the exact five-step decrease, not just a nonincrease.
export
0 forcedGapFive : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  (0 originallyForced : ForcedOnTrace ne ke left (transitionCount past + 5)) ->
  (anchor : Nat ** (anchorOf ne ke left (transitionCount past + 5) = Just anchor,
    anchorOf ne ke right (transitionCount past) = Just anchor,
    LT (rootDistance ne ke right (transitionCount past)) (rootDistance ne ke left (transitionCount past + 5)),
    rootDistance ne ke left (transitionCount past + 5) = rootDistance ne ke right (transitionCount past) + 5))
forcedGapFive {past} ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit originallyForced =
  case forcedSelectedAnchor ne ke left (MkRootCatalogEntry (transitionCount past + 5) root moving) originallyForced of
    (anchor ** oldAnchor) => case selectedCoordinates ne ke root moving base left right oldQuiet newQuiet later oldSplit newSplit of
      (sameAnchor, sameTarget) => close anchor oldAnchor (trans (sym sameAnchor) oldAnchor) sameTarget
  where
    0 close : (anchor : Nat) -> (0 oldAnchor : anchorOf ne ke left (transitionCount past + 5) = Just anchor) ->
      (0 newAnchor : anchorOf ne ke right (transitionCount past) = Just anchor) ->
      (0 sameTarget : targetPosition ne ke left (transitionCount past + 5) = targetPosition ne ke right (transitionCount past)) ->
      (selected : Nat ** (anchorOf ne ke left (transitionCount past + 5) = Just selected,
        anchorOf ne ke right (transitionCount past) = Just selected,
        LT (rootDistance ne ke right (transitionCount past)) (rootDistance ne ke left (transitionCount past + 5)),
        rootDistance ne ke left (transitionCount past + 5) = rootDistance ne ke right (transitionCount past) + 5))
    close anchor oldAnchor newAnchor sameTarget =
      case anchoredGapDistance ne ke left right (transitionCount past) 4 anchor oldAnchor newAnchor sameTarget cap of
        (strict, exact) => (anchor ** (oldAnchor, newAnchor, strict, exact))
      where
        0 cap : LTE (targetPosition ne ke right (transitionCount past)) (transitionCount past)
        cap = replace {p = \target => LTE target (transitionCount past)} (sym (trans
          (targetAtJoinedRoot newQuiet base right (MkRootCatalogEntry (transitionCount past) root moving) later newSplit)
          (cong (\seen => targetRows (anchorOf ne ke base) seen (scanRootCatalog 0 base)) newAnchor)))
          (anchoredTargetCap ne ke base anchor (anchorDoesNotSeeFuture ne ke right (transitionCount past) anchor newAnchor))
