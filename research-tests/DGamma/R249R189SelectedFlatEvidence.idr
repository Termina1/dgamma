module DGamma.R249R189SelectedFlatEvidence

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R246OperationalFinite
import DGamma.R249R189CapitalsForStep
import DGamma.R249R189MappedSupports

%default total
%unbound_implicits off

||| Restrict the fixture to the exact native pair, its own two produced
||| capitals, and the canonical selector's separate actual reached tape.
||| The bridge is indexed by the finite occurrence map of that selection.
public export
0 R249R189SelectedFlatEvidence : Type
R249R189SelectedFlatEvidence =
  (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
   safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle **
   step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety **
   inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step) **
   identity : currentNameBijection (endpointRenaming inputs) = identityNameBijection **
   a9 : GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
    (restoredIndependentTrace False) (blockSwapTrace step) (generatedGenerationBijection inputs) **
   selected : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) inputs
    (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step)) (r249R189MappedSupports step inputs identity) **
   ReplayedCanonicalEndpointBridge Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) inputs (fst (r249R189CapitalsForStep step))
    (operationalTargetTrace selected) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized selected)))
    (snd (r249R189CapitalsForStep step)))
