module DGamma.R249R189FiniteConfluenceForStep

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249ExactEndpointFromIdentityRelay
import DGamma.R249R189CapitalsForStep

%default total
%unbound_implicits off

||| Restricted, no-withdrawal original-endpoint result. Both schedules are
||| built, and the original endpoint quotient comes from the actual replay
||| relation, independent of any literal final-state equality.
public export
0 r249R189FiniteConfluenceForStep :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)) ->
  currentNameBijection (endpointRenaming inputs) = identityNameBijection ->
  ConfluenceResult Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
r249R189FiniteConfluenceForStep step inputs identity =
  MkConfluenceResult (canonicalSchedule (fst (r249R189CapitalsForStep step))) (canonicalSchedule (snd (r249R189CapitalsForStep step)))
    (generatedRegistrationTree inputs) (endpointRenaming inputs)
    (r249ExactEndpointFromIdentityRelay r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step) inputs identity (blockSwapEndpoint step))
