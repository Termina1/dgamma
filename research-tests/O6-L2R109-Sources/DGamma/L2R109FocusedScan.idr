module DGamma.L2R109FocusedScan

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R10PhaseScan
import DGamma.L2R72ResearchTrail

%default total
%unbound_implicits off

||| Executable observations on the scanner's literal input, not a proof
||| that every selected move passes forcing, phase or distance tests.
public export
record FocusedScan {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key)
    {0 a, z : SystemState name key value world error} {0 tape : Transitions a z}
    (0 trail : DGamma.CP3.AvailabilityTrace name key world error value tape)
    (root : name) (moving : Component key value world error) (slot : Nat) where
  constructor ObservedFocusedScan
  forceObservation : ForcedClassificationAt name key world error value ne ke (researchTrail trail) (MkRootCatalogEntry slot root moving)
  phaseObservation : Bool
  0 phaseRead : phaseScanOk ne ke (researchTrail trail) = phaseObservation
  distanceObservation : Nat
  0 distanceRead : rootDistance ne ke (researchTrail trail) slot = distanceObservation
