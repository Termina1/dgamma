module DGamma.L2R81NativePhaseEventsAppend

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R32PrefixCausality

%default total
%unbound_implicits off

||| Prefix and suffix are native chains, so phase events retain each
||| action's own source. No comparison of registries or phase deciders.
export
0 nativePhaseEventsAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, pivot, final : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {tail : Transitions pivot final} -> (ne : DecEq name) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (later : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tail) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past tail)) ->
  phaseEvents ne full = phaseEvents ne base ++ phaseEvents ne later
nativePhaseEventsAppend {name} {key} {world} {error} {value} {pivot} {final} {tail} ne base later full =
  trans (cong (phaseEvents ne) (trans (nativeResearchTapeExact full)
    (sym (nativeResearchTapeExact (appendAvailability base later))))) (appendEvents base)
  where
    0 appendEvents : {start : SystemState name key value world error} -> {lead : Transitions start pivot} ->
      (pref : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value lead) ->
      phaseEvents ne (appendAvailability pref later) = phaseEvents ne pref ++ phaseEvents ne later
    appendEvents (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) = Refl
    appendEvents (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired _ _ op _ _) _ rest) =
      cong ((phaseActionOwner ne source op, isLifecycleAction op) ::) (appendEvents rest)
