module DGamma.R248R189SelectedAllNameCut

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
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.R248R189SelectedExecution
import DGamma.R248ReplaySpanAllNameCut
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Produce the all-name relation at the actual target of the new R189
||| selector and the independently present endpoint of the old source
||| (also the end of the literal right-first trace). This consumes the
||| selected execution's relational proof; it identifies no target tape
||| and supplies no independent canonical capital.
public export
0 r248R189SelectedAllNameCut :
  (swap : AdjacentActorOrderSwap Nat [0,1] [1,0] **
    final : SystemState Nat R45Key R45Value Unit String **
    target : Transitions (restoredIndependentState 0) final **
    (OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
      (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target,
     O20AllNameCut Nat R45Key Unit String R45Value r45NameEq identityNameBijection final (restoredIndependentState 6)))
r248R189SelectedAllNameCut = consume r248R189SelectedExecution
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
         O20AllNameCut Nat R45Key Unit String R45Value r45NameEq identityNameBijection final (restoredIndependentState 6)))
    consume (swap ** final ** target ** realization) =
      (swap ** final ** target ** (realization, r248ReplaySpanAllNameCut r45NameEq r45KeyEq
        (operationalPermutationEndpoint r45NameEq r45KeyEq realization)
        (relationalReplayEndpointReflexiveSpike r45NameEq r45KeyEq (restoredIndependentState 6)
          (replayFinalWellFormed restoredIndependentBundle))))
