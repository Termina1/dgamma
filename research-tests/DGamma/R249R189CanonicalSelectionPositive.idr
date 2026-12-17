module DGamma.R249R189CanonicalSelectionPositive

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R248SelectLegacyAdjacent
import DGamma.R248SelectLegacyCanonicalAdjacent
import DGamma.R249ClosingFreeDone
import DGamma.R249FixedOrderAlreadySorted
import DGamma.R249NativeCanonicalDone
import DGamma.R249CanonicalSelectionTransfersSuccess
import DGamma.R249R189CapitalsForStep
import DGamma.R249R189LegacySuccessAtWord
import DGamma.R249R189MappedSupports
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Success of the actual canonical selector at the two built capital
||| projections. The accepted map makes its requested word [1,0]; the
||| positive branch is inherited from the real native checker, not a
||| supplied target tape, chosen swap, or preselected safety certificate.
public export
0 r249R189CanonicalSelectionPositive :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)) ->
  (identity : currentNameBijection (endpointRenaming inputs) = identityNameBijection) ->
  isJust (r248SelectLegacyCanonicalAdjacent r45Protocol r45NameEq r45KeyEq inputs
    (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step)) (r249R189MappedSupports step inputs identity)
    restoredIndependentUnique) = True
r249R189CanonicalSelectionPositive step inputs identity =
  r249CanonicalSelectionTransfersSuccess r45Protocol r45NameEq r45KeyEq
    {left = restoredIndependentTrace False} {right = blockSwapTrace step} inputs
    (fst (r249R189CapitalsForStep step)) (snd (r249R189CapitalsForStep step)) (r249R189MappedSupports step inputs identity)
    restoredIndependentUnique
    (r249R189LegacySuccessAtWord (map (renameBackward (currentNameBijection (endpointRenaming inputs))) [1,0])
      (cong (\renaming => map (renameBackward renaming) [1,0]) identity)
      (capitalCanonicalUniqueInsertions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (fst (r249R189CapitalsForStep step)) restoredIndependentUnique))
