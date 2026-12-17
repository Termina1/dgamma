module DGamma.R249R189SelectedInputs

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R249R189SelectedA9
import DGamma.R249R189InputsForStep

%default total
%unbound_implicits off

||| Both exact input packages on the original R189 tape and the very target
||| returned by the R248 selector. CP3's map is authenticated by both root
||| pairs and the independently scanned live maps; A9 uses that same map.
public export
0 r249R189SelectedInputs :
  (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
    final : SystemState Nat R45Key R45Value Unit String **
    target : Transitions (restoredIndependentState 0) final **
    inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) target **
    (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
     GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
      (restoredIndependentTrace False) target (generatedGenerationBijection inputs),
     currentNameBijection (endpointRenaming inputs) = identityNameBijection))
r249R189SelectedInputs = consume r249R189SelectedA9
  where
    0 inputsFor : {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
      {final : SystemState Nat R45Key R45Value Unit String} -> {target : Transitions (restoredIndependentState 0) final} ->
      OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target ->
      (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) target **
        (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
         currentNameBijection (endpointRenaming inputs) = identityNameBijection))
    inputsFor (OperationalActorStep _ _ _ _ _ step (OperationalActorDone _ _)) = r249R189InputsForStep step

    0 consume :
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
        final : SystemState Nat R45Key R45Value Unit String **
        target : Transitions (restoredIndependentState 0) final **
        (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
         GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
          (restoredIndependentTrace False) target identityRegistrationGenerationBijection)) ->
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
        final : SystemState Nat R45Key R45Value Unit String **
        target : Transitions (restoredIndependentState 0) final **
        inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (restoredIndependentTrace False) target **
        (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
         GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
          (restoredIndependentTrace False) target (generatedGenerationBijection inputs),
         currentNameBijection (endpointRenaming inputs) = identityNameBijection))
    consume (swap ** final ** target ** (selected, a9)) =
      case inputsFor selected of
        (inputs ** (generationMap, currentMap)) => (swap ** final ** target ** inputs ** (selected,
          replace {p = GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq (restoredIndependentTrace False) target}
            (sym generationMap) a9, currentMap))
