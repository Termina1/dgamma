module DGamma.CP5L3R30InputRosters

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6AcceptedDiscardSides
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedScannerLive
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30RightScannerLive
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the supplied input's own endpoints. No use of the crossed input,
||| its raw bijection or its choice of historical stamp correspondence.
public export
0 l3r30InputRosters :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  ( leftFinalGenerations (generatedRegistrationTree inputs) =
      [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
       (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)],
    rightFinalGenerations (generatedRegistrationTree inputs) =
      [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)] )
l3r30InputRosters inputs = case l3r6AcceptedDiscardSides
  (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    (left, right) => (l3r11CrossedScannerLive False left, l3r30RightScannerLive right)
