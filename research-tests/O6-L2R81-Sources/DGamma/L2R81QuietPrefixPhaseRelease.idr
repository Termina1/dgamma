module DGamma.L2R81QuietPrefixPhaseRelease

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan
import DGamma.L2R74QuietExtension
import DGamma.L2R81NativePhaseEventsAppend
import DGamma.L2R81NativePhaseEventsLength
import DGamma.L2R81PhaseReleaseCheckPrefix

%default total
%unbound_implicits off

||| Specialize stopping to the actual tape split and the native length.
||| Quietness is used by callers to obtain the strict release bound.
export
0 quietPrefixPhaseRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (actor : name) -> (slot : Nat) -> (0 early : LT slot (transitionCount past)) ->
  phaseReleaseCheck ne actor 0 slot False (phaseEvents ne full) = phaseReleaseCheck ne actor 0 slot False (phaseEvents ne base)
quietPrefixPhaseRelease {ne} (MkQuietExtension _ tail Refl _) base full actor slot early =
  trans (cong (phaseReleaseCheck ne actor 0 slot False) (nativePhaseEventsAppend ne base tail full))
    (phaseReleaseCheckPrefix ne actor slot (phaseEvents ne base) (phaseEvents ne tail)
      (replace {p = LT slot} (sym (nativePhaseEventsLength ne base)) early))
