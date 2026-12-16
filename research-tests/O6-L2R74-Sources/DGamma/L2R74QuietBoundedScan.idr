module DGamma.L2R74QuietBoundedScan

import Data.Bool
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Independently compute the old bounded scanner on a quiet native tail.
||| This is guard elimination, not a conversion from omega membership.
export
0 quietBoundedScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> {tail : Transitions pivot final} ->
  (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tail) ->
  (0 quiet : ReleaseQuietCuts ne ke seed past tail) -> scanReleaseOrdinals ne ke seed offset bound trail = []
quietBoundedScan ne ke seed past offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) NativeCutEnd = Refl
quietBoundedScan ne ke seed past offset bound
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source edge@(Fired _ _ action _ _) _ later)
    (NativeCutStep rejects remains) =
  rewrite rejects in rewrite andFalseFalse (offset < bound) in
  quietBoundedScan ne ke seed (appendTransitions past (MoreTransitions edge NoTransitions)) (S offset) bound later remains
