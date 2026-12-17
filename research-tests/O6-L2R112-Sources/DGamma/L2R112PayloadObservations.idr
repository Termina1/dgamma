module DGamma.L2R112PayloadObservations

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10PhaseScan
import DGamma.L2R72ResearchTrail
import DGamma.L2R112NativeInput

%default total
%unbound_implicits off

||| Read from the actual source and terminal tapes. Zero successful moves
||| preserve the phase value but do not imply that value was True.
public export
record PayloadObservations {name, key, world, error : Type} {value : key -> Type}
    {0 initialName : DecEq name} {0 initialKey : DecEq key} {0 initial : SystemState name key value world error}
    (0 ne : DecEq name) (0 ke : DecEq key) (0 source, terminal : NativeInput initialName initialKey initial)
    (0 successes : Nat) where
  constructor PayloadObserved
  0 orderedEndpoint : runtimeSnapshot (destination source) = runtimeSnapshot (destination terminal)
  0 externalOrder : (observe : DecEq name) -> SameExternalOrchestration observe (tape source) (tape terminal)
  0 physicalCount : transitionCount (tape source) = transitionCount (tape terminal)
  0 phaseAgreement : phaseScanOk ne ke (researchTrail (availability source)) = phaseScanOk ne ke (researchTrail (availability terminal))
  0 positivePhase : LT 0 successes -> phaseScanOk ne ke (researchTrail (availability terminal)) = True
