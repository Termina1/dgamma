module DGamma.R255SecondReturnWordMember

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253CrossingWordFold
import DGamma.R253WordRuns
import DGamma.R254LifeBy
import DGamma.R255ReachedBlockReadLife
import DGamma.R255TripleSecondOwners
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Feed the second native crossing sequence the actual first-origin
||| bounded read guards. The search result includes the returned word.
public export
0 r255SecondReturnWordMember :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {firstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {firstSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises firstSafe) ->
  {swap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)} ->
  (second : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) safe) ->
  Elem (o19ActionWord (blockSwapTrace second)) (r253WordRuns (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 4)
    (finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation second))) (o19ActionWord (blockSwapTrace first)))
r255SecondReturnWordMember first {swap} {safe} second = r253CrossingWordFold
  (blockCrossingLabels (blockSwapWholeDerivation second)) (everyCrossingUsesSelectedBlocks (blockSwapWholeDerivation second))
  (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 4)
  (approve (decomposedBlock (blockSwapBlocks first) (actorLeft swap) (safetyLeftInOrder safe)) 1
    (fst (r255TripleSecondOwners swap)) (\same => case same of Refl impossible))
  (approve (decomposedBlock (blockSwapBlocks first) (actorRight swap) (safetyRightInOrder safe)) 4
    (snd (r255TripleSecondOwners swap)) (\same => case same of Refl impossible))
  where
    0 approve : {actor : Nat} ->
      (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor (blockSwapTrace first)) ->
      (expected : Nat) -> actor = expected -> Not (expected = 0) ->
      (i : Nat) -> LT i (actorBlockTransitionCount block) -> (label : Action Nat R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value (transitionCount (traceBeforeBlock block) + i) (blockSwapTrace first) = Just label ->
      r254LifeBy r45NameEq expected label = True
    approve block expected owner nonzero i bound label observed =
      trans (sym (cong (\n => r254LifeBy r45NameEq n label) owner))
        (r255ReachedBlockReadLife (blockSwapOccurrenceCorrespondence first) (\same => nonzero (trans (sym owner) same))
          block i bound label observed)
