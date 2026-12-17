module DGamma.R249R189NoClosingPair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import DGamma.R246OperationalFinite
import DGamma.R249AbsentFromReplayOrigin
import DGamma.R249NoClosingWithoutUnload
import DGamma.R249R189SourceNoUnload

%default total
%unbound_implicits off

||| The original has no Unload at any physical ordinal. The actual replay
||| origin sends a hypothetical reached Unload back to that same native
||| source domain. This is independence from the completely separate A9 test.
public export
0 r249R189NoClosingPair :
  {swap : AdjacentActorOrderSwap Nat [0,1] [1,0]} ->
  {final : SystemState Nat R45Key R45Value Unit String} -> {target : Transitions (restoredIndependentState 0) final} ->
  OperationalActorPermutation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    (ActorPermutationStep swap ActorPermutationDone) (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle target ->
  (NoClosingEpisodes Nat R45Key Unit String R45Value r45NameEq r45KeyEq (restoredIndependentTrace False),
   NoClosingEpisodes Nat R45Key Unit String R45Value r45NameEq r45KeyEq target)
r249R189NoClosingPair selected =
  (r249NoClosingWithoutUnload (\actor, hit => r249R189SourceNoUnload (locatedActionOrdinal hit) actor
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False) (LUnload actor) hit)),
   r249NoClosingWithoutUnload (\actor, hit => r249AbsentFromReplayOrigin (restoredIndependentTrace False)
    (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite selected)) (LUnload actor)
    (\ordinal => r249R189SourceNoUnload ordinal actor) hit))
