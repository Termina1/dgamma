module DGamma.L2R69StemRootCuts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32RouteBirths
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R66RootBirthNames
import DGamma.L2R69RootlessCuts
import DGamma.Metatheory
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Root0 is the literal initial checked insertion. The rest of the
||| actual stem contains only lifecycle, ChildOf births and Retire.
export
0 stemRootCuts : NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries))
  (NoTransitions {state = siblingState 0}) siblingPrefix
stemRootCuts = NativeCutStep (alignedRootBirthFact (fst fixtureDictionaries) (snd fixtureDictionaries)
  NoTransitions 0 (siblingProgram [0,1,2]) OInsertTag Refl AtProductionOrigin)
  (rootlessCuts (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MoreTransitions (siblingEdge 0) NoTransitions) rest Refl)
  where
    0 rest : Transitions (siblingState 1) (siblingState 10)
    rest = MoreTransitions (siblingEdge 1) (MoreTransitions (siblingEdge 2)
      (MoreTransitions (siblingEdge 3) (MoreTransitions (siblingEdge 4)
      (MoreTransitions (siblingEdge 5) (MoreTransitions (siblingEdge 6)
      (MoreTransitions (siblingEdge 7) (MoreTransitions (siblingEdge 8)
      (MoreTransitions (siblingEdge 9) NoTransitions))))))))
