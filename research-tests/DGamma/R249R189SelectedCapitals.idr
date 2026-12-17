module DGamma.R249R189SelectedCapitals

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R248R189SelectedExecution
import DGamma.R249R189CapitalsForStep

%default total
%unbound_implicits off

||| Two genuinely produced canonical capitals on the actual native histories
||| of the R248 selection. Neither original nor projection is a guessed tape.
public export
0 r249R189SelectedCapitals :
  (final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
    (IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False),
     IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq target))
r249R189SelectedCapitals = consume r248R189SelectedExecution
  where
    0 consume :
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
       final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
       OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target) ->
      (final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
        (IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False),
         IndependentCanonicalSchedule Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq target))
    consume (_ ** _ ** _ ** OperationalActorStep _ _ _ _ _ step (OperationalActorDone _ _)) =
      (blockSwapFinal step ** blockSwapTrace step ** r249R189CapitalsForStep step)
