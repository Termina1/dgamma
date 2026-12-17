module DGamma.R220ReachedPrintedApplication

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedPrintedPremises
import DGamma.CP5ReachedPruning
import DGamma.CP5ReachedKeywiseEffects
import DGamma.CP5VestigialPruning
import DGamma.CP5Theorem73Reached
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R213TwoProvisionPlan
import DGamma.R220OrderFreeInputs
import DGamma.R220PrintedIndependence
import DGamma.Section3Example

%default total
%unbound_implicits off

||| Keep the result at its exact scanner indices while avoiding expansion
||| of either concrete birth scan at the point of theorem application.
public export
record PairPrintedApplication {0 leftEnd, rightEnd : PairState}
  {0 left : Transitions (r213PairCut 0) leftEnd} {0 right : Transitions (r213PairCut 0) rightEnd}
  (0 inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) where
  constructor MkPairPrintedApplication
  0 reachedComparison : ReachedPrintedConfluenceResult (\_ => exactEquality) inputs

export
0 applyPrintedPair : {leftEnd, rightEnd : PairState} ->
  {left : Transitions (r213PairCut 0) leftEnd} -> {right : Transitions (r213PairCut 0) rightEnd} ->
  (inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right) ->
  ReachedEpisodeInputs r174ProvisionProtocol inputs ->
  PrintedTapeIndependent pairNames pairKeys (\_ => exactEquality) left ->
  PrintedTapeIndependent pairNames pairKeys (\_ => exactEquality) right -> PairPrintedApplication inputs
applyPrintedPair inputs cap ld rd = MkPairPrintedApplication
  (theorem73ConfluenceOrderFreePrinted (\_ => exactEquality) inputs cap ld rd)
