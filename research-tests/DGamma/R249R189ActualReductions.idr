module DGamma.R249R189ActualReductions

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R248R189SelectedExecution
import DGamma.R249ClosingFreeDone
import DGamma.R249R189NoClosingPair
import DGamma.R249ReachedOperationalCapital

%default total
%unbound_implicits off

||| Both actual histories have genuine closing-free reductions. The right
||| reduction uses the actual reached replay bundle, not the original's.
public export
0 r249R189ActualReductions :
  (final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
    (ClosingFreeReduction Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False),
     ClosingFreeReduction Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq target))
r249R189ActualReductions = consume r248R189SelectedExecution
  where
    0 consume :
      (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
       final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
       OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
        (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target) ->
      (final : SystemState Nat R45Key R45Value Unit String ** target : Transitions (restoredIndependentState 0) final **
        (ClosingFreeReduction Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False),
         ClosingFreeReduction Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq target))
    consume (swap ** final ** target ** selected) =
      case r249R189NoClosingPair selected of
        (leftFree, rightFree) =>
          (final ** target **
            (r249ClosingFreeDone r45Protocol r45NameEq r45KeyEq (restoredIndependentTrace False) restoredIndependentBundle leftFree,
             r249ClosingFreeDone r45Protocol r45NameEq r45KeyEq target (snd (r249ReachedOperationalCapital selected)) rightFree))
