module DGamma.R249R189ActualConfluence

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249R189FiniteConfluenceForStep
import DGamma.R249R189SelectedInputs

%default total
%unbound_implicits off

||| One original-endpoint ConfluenceResult, not a proof of the universal
||| theorem. This is the attained root-only R189 pair and accepted maps.
public export
0 r249R189ActualConfluence :
  (final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
    inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) target **
    ConfluenceResult Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (restoredIndependentTrace False) target (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)))
r249R189ActualConfluence = consume r249R189SelectedInputs
  where
    0 consume :
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
        final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
        inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) target **
        (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
         GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
          (restoredIndependentTrace False) target (generatedGenerationBijection inputs),
         currentNameBijection (endpointRenaming inputs) = identityNameBijection)) ->
      (final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
        inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) target **
        ConfluenceResult Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (restoredIndependentTrace False) target (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)))
    consume (_ ** _ ** _ ** inputs ** (OperationalActorStep _ _ _ _ _ step (OperationalActorDone _ _), _, identity)) =
      (blockSwapFinal step ** blockSwapTrace step ** inputs ** r249R189FiniteConfluenceForStep step inputs identity)
