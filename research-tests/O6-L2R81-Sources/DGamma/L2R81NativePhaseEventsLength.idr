module DGamma.L2R81NativePhaseEventsLength

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R10PhaseScan

%default total
%unbound_implicits off

||| The phase scanner has one event per actual native transition.
export
0 nativePhaseEventsLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  length (phaseEvents ne trail) = transitionCount run
nativePhaseEventsLength ne (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) = Refl
nativePhaseEventsLength ne (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep _ (Fired _ _ _ _ _) _ rest) =
  cong S (nativePhaseEventsLength ne rest)
