module DGamma.L2R73CertifySeedInterval

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R3Attached
import DGamma.L2R14PhaseSeed
import DGamma.L2R17PhaseInterval
import DGamma.L2R73SeedIntervalGeometry
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R3Attached
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Dependently assemble the existing phase fields directly so the chosen
||| seed and core counts remain exposed. The interval came from the actual
||| history cut, not from an old phase carried into a new suffix.
export
0 certifySeedInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (pack : AcceptedAnchorSeed ne ke trail entry) ->
  (actor : name) ->
  (interval : NativePhaseInterval name key world error value ne actor (catalogComponent (seedEntry pack)) run (pred (anchorCut pack))) ->
  CertifiedSeedPhase pack
certifySeedInterval ne ke trail entry pack actor interval =
  case seedIntervalGeometry ne ke trail entry pack actor interval of
    (extent, minimumWidth, bounded) =>
      case phaseSeedAcceptedParts ne ke trail entry (seedEntry pack) (anchorCut pack) (seedCheck pack) of
        (earlier, forced, _, _) => MkCertifiedSeedPhase
          (MkForcedRootPhase (seedEntry pack) (seedInCatalog pack) earlier forced actor
            (intervalStart interval) (intervalEnd interval) (intervalPrefix interval) (intervalCore interval) (intervalSuffix interval)
            (intervalOwned interval) (intervalSplit interval) (intervalRelease interval) (lifeAction interval) (intervalLife interval)
            True (intervalIsLife interval) Refl (intervalLifeActor interval) (intervalLifeStrictlyBefore interval)
            (intervalReleaseLastCount interval)
            (trans (anchorObserved pack) (cong Just (trans (sym extent)
              (cong (transitionCount (intervalPrefix interval) +) (intervalReleaseLastCount interval)))))
            (replace {p = \end => LTE end (catalogOrdinal entry)} (sym extent) bounded))
          Refl extent minimumWidth
