module DGamma.L2R88PrefixReleaseSaturated

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R74NativeWindowFull

%default total
%unbound_implicits off

||| Increasing the bound beyond the last native prefix edge adds nothing.
||| Both scans denote the same ordered list through the native window.
export
0 prefixReleaseSaturated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut : SystemState name key value world error} -> {past : Transitions first cut} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) -> (extra : Nat) ->
  scanReleaseOrdinals ne ke seed 0 (transitionCount past + extra) base =
  scanReleaseOrdinals ne ke seed 0 (transitionCount past) base
prefixReleaseSaturated {past} ne ke seed base extra =
  trans (releaseScanFromWindow ne ke seed 0 (transitionCount past + extra) base)
    (trans (nativeWindowFull ne ke seed past 0 extra)
      (sym (releaseScanFromWindow ne ke seed 0 (transitionCount past) base)))
