module DGamma.L2R82PassageSelectedCoordinates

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
import DGamma.L2R74QuietExtension
import DGamma.L2R81QuietJoinedCoordinates
import DGamma.L2R82PassageOldCatalog
import DGamma.L2R82PassageNewCatalog

%default total
%unbound_implicits off

||| The selected row moves physically, but its source-aware anchor and
||| full target are peers over the very same quiet prefix.
export
0 passageSelectedCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) -> (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (anchorOf ne ke left (transitionCount (passagePrefix passage) + 1) = anchorOf ne ke right (transitionCount (passagePrefix passage)),
   targetPosition ne ke left (transitionCount (passagePrefix passage) + 1) = targetPosition ne ke right (transitionCount (passagePrefix passage)))
passageSelectedCoordinates {name} {key} {world} {error} {value} {ne} {ke} passage oldQuiet newQuiet base left right skip =
  replace {p = \at => (anchorOf ne ke left (cut + 1) = anchorOf ne ke right at,
    targetPosition ne ke left (cut + 1) = targetPosition ne ke right at)} (plusZeroRightNeutral cut)
    (quietJoinedCoordinates oldQuiet newQuiet base left right (passageRoot passage) (passageComponent passage) 1 0
      later later (trans (passageOldCatalog ne ke passage base left skip) (joined (sym step)))
      (trans (passageNewCatalog ne ke passage base right skip) (joined (sym (plusZeroRightNeutral cut)))))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 later : List (RootCatalogEntry name key world error value)
    later = scanRootCatalog (S (S cut)) (passageOldTailTrail passage)

    0 step : cut + 1 = S cut
    step = trans (sym (plusSuccRightSucc cut 0)) (cong S (plusZeroRightNeutral cut))

    0 joined : {a, b : Nat} -> (0 eq : a = b) ->
      scanRootCatalog 0 base ++ MkRootCatalogEntry a (passageRoot passage) (passageComponent passage) :: later =
      scanRootCatalog 0 base ++ MkRootCatalogEntry b (passageRoot passage) (passageComponent passage) :: later
    joined eq = cong (\at => scanRootCatalog 0 base ++ MkRootCatalogEntry at (passageRoot passage) (passageComponent passage) :: later) eq
