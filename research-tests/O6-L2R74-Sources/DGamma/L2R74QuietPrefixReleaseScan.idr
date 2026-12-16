module DGamma.L2R74QuietPrefixReleaseScan

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R32PrefixCausality
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietBoundedScan

%default total
%unbound_implicits off

||| Tally any payload and bound on the actual whole tape by scanning just
||| the common prefix. That prefix keeps its real checked sources.
export
0 quietPrefixReleaseScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (seed : Component key value world error) -> (offset, bound : Nat) ->
  scanReleaseOrdinals ne ke seed offset bound trail = scanReleaseOrdinals ne ke seed offset bound base
quietPrefixReleaseScan {ne} {ke} {past} (MkQuietExtension tail seen Refl quiet) base trail seed offset bound =
  trans (cong (scanReleaseOrdinals ne ke seed offset bound)
    (trans (nativeResearchTapeExact trail) (sym (nativeResearchTapeExact (appendAvailability base seen)))))
    (trans (snd (retireNativeScanAppend ne ke seed offset bound base seen))
      (trans (cong (scanReleaseOrdinals ne ke seed offset bound base ++)
        (quietBoundedScan ne ke seed past (transitionCount past + offset) bound seen (quiet seed)))
        (appendNilRightNeutral (scanReleaseOrdinals ne ke seed offset bound base))))
