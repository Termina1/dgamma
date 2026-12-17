module DGamma.R249R189NoSelectedCanonicalChild

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R246OperationalFinite
import DGamma.R249R189CapitalsForStep
import DGamma.R249R189MappedSupports
import DGamma.R249R189NoOriginalChildBirth

%default total
%unbound_implicits off

||| A hypothetical generated child on this selected target would have an
||| exact replay origin and then an exact original registration origin.
||| Hence the R8 supported-generated clause has empty domain for this
||| fixture; support of the two literal roots does not exercise that clause.
public export
0 r249R189NoSelectedCanonicalChild :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)) ->
  (identity : currentNameBijection (endpointRenaming inputs) = identityNameBijection) ->
  (selected : CertifiedOperationalCanonicalPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (restoredIndependentTrace False) (blockSwapTrace step) inputs (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step))
    (r249R189MappedSupports step inputs identity)) ->
  {child, parent : Nat} -> {component : Component R45Key R45Value Unit String} ->
  LocatedGeneratedRegistration child parent component (operationalTargetTrace selected) -> Void
r249R189NoSelectedCanonicalChild step inputs identity selected birth =
  r249R189NoOriginalChildBirth (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence (fst (r249R189CapitalsForStep step)))
    (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized selected))) birth))
