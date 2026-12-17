module DGamma.R249R189SelectedFlatForStep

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
import DGamma.R249R189CanonicalSelectionPositive
import DGamma.R249R189CapitalsForStep
import DGamma.R249R189MappedSupports
import Data.Maybe

%default total
%unbound_implicits off

||| Extract the actual positive canonical selector result and feed R248's
||| full flat bridge at THAT reached tape and exact finite occurrence map.
||| The separate native relay connects the canonical finals, without
||| identifying the selector's output with any earlier returned tape.
public export
0 r249R189SelectedFlatForStep :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)) ->
  (identity : currentNameBijection (endpointRenaming inputs) = identityNameBijection) ->
  GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
    (restoredIndependentTrace False) (blockSwapTrace step) (generatedGenerationBijection inputs) ->
  (selected : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) inputs (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step))
    (r249R189MappedSupports step inputs identity) **
    ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (restoredIndependentTrace False) (blockSwapTrace step) inputs (fst (r249R189CapitalsForStep step))
      (operationalTargetTrace selected) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized selected)))
      (snd (r249R189CapitalsForStep step)))
r249R189SelectedFlatForStep step inputs identity a9 =
  consume (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step))
    (r249R189MappedSupports step inputs identity) (r249R189CanonicalRelay step)
    (r248SelectLegacyCanonicalAdjacent r45Protocol r45NameEq r45KeyEq inputs
      (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step))
      (r249R189MappedSupports step inputs identity) restoredIndependentUnique)
    (r249R189CanonicalSelectionPositive step inputs identity)
  where
    0 consume :
      (leftCapital : IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False)) ->
      (rightCapital : IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (blockSwapTrace step)) ->
      (matching : MappedCanonicalSupportOrders Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (restoredIndependentTrace False) (blockSwapTrace step) (currentNameBijection (endpointRenaming inputs))
        (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
      RelationalReplayEndpoint Nat R45Key Unit String R45Value r45NameEq r45KeyEq
        (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital)) ->
      (seen : Maybe (CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital rightCapital matching)) ->
      isJust seen = True ->
      (selected : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital rightCapital matching **
        ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital
          (operationalTargetTrace selected) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized selected))) rightCapital)
    consume leftCapital rightCapital matching relay Nothing positive = case positive of Refl impossible
    consume leftCapital rightCapital matching relay (Just selected) positive =
      (selected ** r248R8FlatFromCanonicalSpan r45Protocol r45NameEq r45KeyEq
        (restoredIndependentTrace False) (blockSwapTrace step) inputs leftCapital rightCapital {matching} selected
        restoredIndependentUnique (blockSwapUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq step restoredIndependentUnique)
        a9 identity relay)
