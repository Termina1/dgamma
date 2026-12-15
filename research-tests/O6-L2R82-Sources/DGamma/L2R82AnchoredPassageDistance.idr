module DGamma.L2R82AnchoredPassageDistance

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R18NativePassage
import DGamma.L2R31CausalAnchor
import DGamma.L2R74QuietExtension
import DGamma.L2R74TargetRows
import DGamma.L2R74TargetAtJoinedRoot
import DGamma.L2R74AnchoredTargetCap
import DGamma.L2R81AnchoredGapDistance
import DGamma.L2R82PassageNewCatalog
import DGamma.L2R82PassageSelectedCoordinates

%default total
%unbound_implicits off

||| General one-slot instance of the R81 distance law. Observe the actual
||| early anchor; the non-saturation cap follows from prefix slots, not a
||| separate target bound supplied by the caller.
export
0 anchoredPassageDistance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) -> (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (anchor : Nat) -> (0 anchored : anchorOf ne ke right (transitionCount (passagePrefix passage)) = Just anchor) ->
  (LT (rootDistance ne ke right (transitionCount (passagePrefix passage)))
      (rootDistance ne ke left (S (transitionCount (passagePrefix passage)))),
   rootDistance ne ke left (S (transitionCount (passagePrefix passage))) =
     rootDistance ne ke right (transitionCount (passagePrefix passage)) + 1)
anchoredPassageDistance {ne} {ke} passage oldQuiet newQuiet base left right skip anchor anchored =
  case passageSelectedCoordinates passage oldQuiet newQuiet base left right skip of
    (sameAnchor, sameTarget) => replace {p = \at => (LT (rootDistance ne ke right cut) (rootDistance ne ke left at),
      rootDistance ne ke left at = rootDistance ne ke right cut + 1)}
      (trans (sym (plusSuccRightSucc cut 0)) (cong S (plusZeroRightNeutral cut)))
      (anchoredGapDistance ne ke left right cut 0 anchor (trans sameAnchor anchored) anchored sameTarget cap)
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 cap : LTE (targetPosition ne ke right cut) cut
    cap = replace {p = \pos => LTE pos cut} (sym (trans
      (targetAtJoinedRoot newQuiet base right (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))
        (scanRootCatalog (S (S cut)) (passageOldTailTrail passage)) (passageNewCatalog ne ke passage base right skip))
      (cong (\seen => targetRows (anchorOf ne ke base) seen (scanRootCatalog 0 base)) anchored)))
      (anchoredTargetCap ne ke base anchor (anchorDoesNotSeeFuture ne ke right cut anchor anchored))
