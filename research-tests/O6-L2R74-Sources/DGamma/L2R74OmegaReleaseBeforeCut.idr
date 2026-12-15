module DGamma.L2R74OmegaReleaseBeforeCut

import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R14PhaseRelease
import DGamma.L2R32PhysicalCuts
import DGamma.L2R73GuardFromNativeRelease
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| Invert the unrestricted omega scan into the actual native Remove.
||| The source guard is true (R73 B07) but a suffix cursor would make that
||| very guard false. No omega-to-bounded membership conversion is used.
export
0 omegaReleaseBeforeCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  {initial, pivot, final : SystemState name key value world error} ->
  (past : Transitions initial pivot) -> (tail : Transitions pivot final) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past tail)) ->
  (0 quiet : ReleaseQuietCuts ne ke seed past tail) ->
  (slot : Nat) -> (0 member : Elem slot (releaseOrdinalScan ne ke seed trail)) ->
  LT slot (transitionCount past)
omegaReleaseBeforeCut ne ke seed past tail trail quiet slot member =
  case phaseReleaseAtOrdinal ne ke seed trail slot member of
    ((actor ** release) ** exact) =>
      notLTEImpliesGT {a = transitionCount past} {b = slot} (rejectAfter actor release exact)
  where
    0 rejectAfter : (actor : name) ->
      (release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor (appendTransitions past tail) seed) ->
      (0 exact : locatedActionOrdinal (releaseOccurrence release) = slot) ->
      LTE (transitionCount past) slot -> Void
    rejectAfter actor release exact beyond = absurd (trans (sym (suffixFactForLocated
      (ReleaseGuardFalse ne ke seed) past tail quiet (releaseOccurrence release)
      (replace {p = LTE (transitionCount past)} (sym exact) beyond)))
      (trans (cong (ownChildReleaseStep ne ke seed (actionBeforeState (releaseOccurrence release)))
        (locatedAction (releaseOccurrence release))) (guardFromNativeRelease ne ke actor seed release)))
