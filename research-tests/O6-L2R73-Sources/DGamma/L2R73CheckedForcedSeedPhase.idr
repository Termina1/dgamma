module DGamma.L2R73CheckedForcedSeedPhase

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
import DGamma.L2R10PhaseScan
import DGamma.L2R7Classifier
import DGamma.L2R13ForcedAnchor
import DGamma.L2R73AcceptAnchorSeed
import DGamma.L2R73ReadCertifiedSeedPhase
import Data.List.Elem
import DGamma.L2R3Attached
import DGamma.L2R14PhaseSeed
import DGamma.L2R17PhaseInterval
import DGamma.L2R73CertifySeedInterval
import DGamma.L2R73SeedPhysicalRead
import DGamma.L2R73RequireAcceptedSeedRead
import DGamma.L2R73SeedReleaseHistory
import DGamma.L2R73DecodeSeedHistory
import DGamma.L2R73IntervalAtSeedOrdinal
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R3Attached
import DGamma.L2R72NativeActionRead
import DGamma.L2R73AcceptedAnchorSeed
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Quantify over any genuine forced catalog member of a scanner-accepted
||| tape. The independent closure derivation establishes a nonempty anchor;
||| it does not prescribe which accepted seed or Remove is selected there.
export
0 checkedForcedSeedPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (0 checked : phaseScanOk ne ke trail = True) -> (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  (0 forced : ForcedOnTrace ne ke trail (catalogOrdinal entry)) ->
  (pack : AcceptedAnchorSeed ne ke trail entry ** CertifiedSeedPhase pack)
checkedForcedSeedPhase {name} {key} {world} {error} {value} run ne ke trail checked entry member forced =
  fromClassified (observeForcedClassification ne ke trail entry member)
  where
    0 finish : (pack : AcceptedAnchorSeed ne ke trail entry) ->
      (selected : AcceptedAnchorSeed ne ke trail entry ** CertifiedSeedPhase selected)
    finish pack = (pack ** readCertifiedSeedPhase run ne ke trail entry pack)

    0 fromClassified : ForcedClassificationAt name key world error value ne ke trail entry ->
      (pack : AcceptedAnchorSeed ne ke trail entry ** CertifiedSeedPhase pack)
    fromClassified classified = case forcedAnchorJust ne ke trail (catalogOrdinal entry)
      (classifierObserved classified) (classifierEquation classified) (classifierComplete classified forced) of
        (anchor ** present) => finish (acceptAnchorSeed ne ke trail entry member checked anchor present)
