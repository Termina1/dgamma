module DGamma.R249R189TryExactCanonicalBridge

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R246OperationalFinite
import DGamma.R248R8FlatFromCanonicalSpan
import DGamma.R248SelectLegacyCanonicalAdjacent
import DGamma.R249R189CanonicalRelay
import DGamma.R249R189CapitalsForStep
import DGamma.R249R189MappedSupports

%default total
%unbound_implicits off

||| Run the real canonical selector on these produced capitals. On success
||| consume its *own* operational target via R248's canonical-span bridge.
||| The opposite leg is the witnessed native relay, not an equality or a
||| claim that the canonical selector returned the older Step's exact tape.
public export
0 r249R189TryExactCanonicalBridge :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)) ->
  (identity : currentNameBijection (endpointRenaming inputs) = identityNameBijection) ->
  GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
    (restoredIndependentTrace False) (blockSwapTrace step) (generatedGenerationBijection inputs) ->
  Maybe (selected : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) inputs (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step))
    (r249R189MappedSupports step inputs identity) **
    ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (restoredIndependentTrace False) (blockSwapTrace step) inputs (fst (r249R189CapitalsForStep step))
      (operationalTargetTrace selected) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized selected)))
      (snd (r249R189CapitalsForStep step)))
r249R189TryExactCanonicalBridge step inputs identity a9 =
  consume (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step))
    (r249R189MappedSupports step inputs identity) (r249R189CanonicalRelay step)
  where
    0 consume :
      (leftCapital : IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False)) ->
      (rightCapital : IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (blockSwapTrace step)) ->
      (matching : MappedCanonicalSupportOrders Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (restoredIndependentTrace False) (blockSwapTrace step) (currentNameBijection (endpointRenaming inputs))
        (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
      RelationalReplayEndpoint Nat R45Key Unit String R45Value r45NameEq r45KeyEq
        (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital)) ->
      Maybe (selected : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital rightCapital matching **
        ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital
          (operationalTargetTrace selected) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized selected))) rightCapital)
    consume leftCapital rightCapital matching relay =
      case r248SelectLegacyCanonicalAdjacent r45Protocol r45NameEq r45KeyEq
        {left = restoredIndependentTrace False} {right = blockSwapTrace step} inputs leftCapital rightCapital matching restoredIndependentUnique of
        Nothing => Nothing
        Just selected => Just (selected ** r248R8FlatFromCanonicalSpan r45Protocol r45NameEq r45KeyEq
          (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital rightCapital {matching} selected
          restoredIndependentUnique (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq step restoredIndependentUnique)
          a9 identity relay)
