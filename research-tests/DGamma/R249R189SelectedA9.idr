module DGamma.R249R189SelectedA9

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R246OperationalFinite
import DGamma.R248R189SelectedExecution
import DGamma.R249AbsentFromReplayOrigin
import DGamma.R249MatchEmptyGeneratedDomains
import DGamma.R249NoGeneratedFromRead
import DGamma.R249R189NoClosingRead

%default total
%unbound_implicits off

||| A9 on the exact native R248 selection. On the right, a hypothetical
||| packet's physical action has an origin on the original six-edge tape.
||| No equality of original and selected coordinates is used.
public export
0 r249R189SelectedA9 :
  (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
    final : SystemState Nat R45Key R45Value Unit String **
    target : Transitions (restoredIndependentState 0) final **
    (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
     GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
       (restoredIndependentTrace False) target identityRegistrationGenerationBijection))
r249R189SelectedA9 = consume r248R189SelectedExecution
  where
    0 consume :
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
        final : SystemState Nat R45Key R45Value Unit String **
        target : Transitions (restoredIndependentState 0) final **
        OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target) ->
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
        final : SystemState Nat R45Key R45Value Unit String **
        target : Transitions (restoredIndependentState 0) final **
        (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
          (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
         GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
           (restoredIndependentTrace False) target identityRegistrationGenerationBijection))
    consume (swap ** final ** target ** selected) =
      (swap ** final ** target ** (selected, r249MatchEmptyGeneratedDomains identityRegistrationGenerationBijection
        (r249NoGeneratedFromRead r45NameEq (restoredIndependentTrace False) r249R189NoClosingRead)
        (\packet => r249AbsentFromReplayOrigin (restoredIndependentTrace False)
          (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite selected))
          (generatedOrchestrationAction Nat R45Key Unit String R45Value (generatedRemoval packet) (generatedActor packet))
          (\ordinal => r249R189NoClosingRead ordinal (generatedActor packet) (generatedRemoval packet))
          (generatedOccurrence packet))))
