module DGamma.R248R189SelectedExecution

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R224LegacySyntax
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R228R189LegacyTwin
import DGamma.R247SupportWordDecision
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SwapOrderWitness
import DGamma.R248CheckNoGeneratedChild
import DGamma.R248CheckSwapSafety
import DGamma.R248CheckLegacyBlocks
import DGamma.R248SelectLegacyAdjacent
import DGamma.R248R189SelectedLegacyAdjacent
import DGamma.CP5ConfluenceLocalDiamondSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Extract the actual nonempty Step/Done realization of the checked
||| selection, keeping the very target it returned. This neither reduces an
||| opaque old R189 step nor labels its source/target as canonical capitals.
public export
0 r248R189SelectedExecution :
  (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
    final : SystemState Nat R45Key R45Value Unit String **
    target : Transitions (restoredIndependentState 0) final **
    OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target)
r248R189SelectedExecution = require (r248SelectLegacyAdjacent r45Protocol r45NameEq r45KeyEq [0,1] [1,0]
  (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle restoredIndependentUnique)
  r248R189SelectedLegacyAdjacent
  where
    0 require : (observed : Maybe (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
      safety : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
        (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle **
      OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
        (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle safety)) ->
      isJust observed = True ->
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
        final : SystemState Nat R45Key R45Value Unit String **
        target : Transitions (restoredIndependentState 0) final **
        OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target)
    require Nothing positive = case positive of Refl impossible
    require (Just (swap ** safety ** step)) positive =
      (swap ** blockSwapFinal step ** blockSwapTrace step **
        OperationalActorStep swap ActorPermutationDone restoredIndependentDecomposition restoredIndependentBundle safety step
          (OperationalActorDone (blockSwapBlocks step) (blockSwapPremises step)))
