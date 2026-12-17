module DGamma.R249R189InputsForStep

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249AbsentFromReplayOrigin
import DGamma.R249LocatePhysicalRead
import DGamma.R249R189NoClosingRead
import DGamma.R249R189NoReachedLateInsert
import DGamma.R249R189NoSourceInsert
import DGamma.R249R189SelectedRootRead
import DGamma.R249SameInputsFromLeadingRoots
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Full CP3 same inputs on the original and the returned step. Both root
||| births and both native endpoint-generation scans are authenticated.
public export
0 r249R189InputsForStep :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle} ->
  (step : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety) ->
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step) **
    (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
     currentNameBijection (endpointRenaming inputs) = identityNameBijection))
r249R189InputsForStep step =
  r249SameInputsFromLeadingRoots r45NameEq r45KeyEq (restoredIndependentTrace False) (blockSwapTrace step)
    0 1 r45Child r45Child Refl Refl (r249R189SelectedRootRead step 0 r45Child Refl) (r249R189SelectedRootRead step 1 r45Child Refl)
    (blockSwapSameExternalInputs step) (fst r249R189NoSourceInsert)
    (\offset, actor => r249R189NoClosingRead (S (S offset)) actor True)
    (r249R189NoReachedLateInsert step) noRightRemove
  where
    0 noRightRemove : (offset, actor : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value (S (S offset)) (blockSwapTrace step) = Just (ORemove actor) -> Void
    noRightRemove offset actor read =
      case r249LocatePhysicalRead (blockSwapTrace step) (S (S offset)) (ORemove actor) read of
        (hit ** _) => r249AbsentFromReplayOrigin (restoredIndependentTrace False) (blockSwapOccurrenceCorrespondence step)
          (ORemove actor) (\ordinal => r249R189NoClosingRead ordinal actor True) hit
