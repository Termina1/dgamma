module DGamma.L2R82QuietMovedBounded

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietPrefixReleaseScan
import DGamma.L2R74NativeWindowFull

%default total
%unbound_implicits off

||| The late bound includes one additional physical slot but its ordered
||| scan still factors through the saturated common prefix.
export
0 quietMovedBounded : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (oldQuiet : QuietExtension ne ke past old) -> (newQuiet : QuietExtension ne ke past new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (seed : Component key value world error) ->
  scanReleaseOrdinals ne ke seed 0 (transitionCount past) right =
    scanReleaseOrdinals ne ke seed 0 (S (transitionCount past)) left
quietMovedBounded {ne} {ke} {past} oldQuiet newQuiet base left right seed =
  trans (quietPrefixReleaseScan newQuiet base right seed 0 cut)
    (trans (sym prefixShift) (sym (quietPrefixReleaseScan oldQuiet base left seed 0 (S cut))))
  where
    0 cut : Nat
    cut = transitionCount past

    0 prefixShift : scanReleaseOrdinals ne ke seed 0 (S cut) base = scanReleaseOrdinals ne ke seed 0 cut base
    prefixShift = trans (releaseScanFromWindow ne ke seed 0 (S cut) base)
      (trans (cong (\bound => nativeReleaseWindow ne ke seed 0 bound past)
        (sym (trans (sym (plusSuccRightSucc cut 0)) (cong S (plusZeroRightNeutral cut)))))
        (trans (nativeWindowFull ne ke seed past 0 1) (sym (releaseScanFromWindow ne ke seed 0 cut base))))
