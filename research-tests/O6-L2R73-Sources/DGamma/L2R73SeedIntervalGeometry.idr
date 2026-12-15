module DGamma.L2R73SeedIntervalGeometry

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R13PhaseEntry
import DGamma.L2R18ForcedPhases
import DGamma.L2R3Attached
import DGamma.L2R17PhaseInterval
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The selected interval really ends at the maximum: count its physical
||| prefix and release-ending core. Strict earlier life forces width >= 2.
||| The maximum's catalog bound therefore bounds this exact core, too.
export
0 seedIntervalGeometry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (pack : AcceptedAnchorSeed ne ke trail entry) ->
  (actor : name) ->
  (interval : NativePhaseInterval name key world error value ne actor (catalogComponent (seedEntry pack)) run (pred (anchorCut pack))) ->
  (transitionCount (intervalPrefix interval) + transitionCount (intervalCore interval) = anchorCut pack,
   LTE 2 (transitionCount (intervalCore interval)), LTE (anchorCut pack) (catalogOrdinal entry))
seedIntervalGeometry ne ke trail entry pack actor interval =
  case phaseAnchorCountBound ne ke trail entry (anchorCut pack) (anchorObserved pack) (checkedEntry pack) (checkedCatalog pack) of
    (bounded, _, positive) =>
      (trans (cong (transitionCount (intervalPrefix interval) +) (intervalReleaseLastCount interval))
        (trans (intervalExclusiveOrdinal interval) positive),
       replace {p = LTE 2} (sym (intervalReleaseLastCount interval)) (givenEarlier (intervalLifeStrictlyBefore interval)),
       bounded)
  where
    0 givenEarlier : {life, release : Nat} -> LT life release -> LTE 2 (S release)
    givenEarlier (LTESucc earlier) = LTESucc (LTESucc LTEZero)
