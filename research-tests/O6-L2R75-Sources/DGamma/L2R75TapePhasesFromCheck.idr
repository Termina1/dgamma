module DGamma.L2R75TapePhasesFromCheck

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R73CertifiedSeedPhase
import DGamma.L2R73CheckedForcedSeedPhase
import DGamma.L2R75TapePhaseEvidence

%default total
%unbound_implicits off

||| This is the same observed-value R73 producer on a typed tape, not a
||| transport of a phase decoded from a different order of the actions.
export
0 tapePhasesFromCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (0 checked : phaseScanOk ne ke trail = True) -> TapePhaseEvidence ne ke trail
tapePhasesFromCheck run ne ke trail checked =
  MkTapePhaseEvidence {ne} {ke} {trail} checked
    (\entry, member, forced => checkedForcedSeedPhase run ne ke trail checked entry member forced)
