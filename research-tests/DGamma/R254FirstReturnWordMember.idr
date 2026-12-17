module DGamma.R254FirstReturnWordMember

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
import DGamma.R254LifeByApprove
import DGamma.R254TripleBoundedClass
import DGamma.R254TripleFirstOwners
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Supply R253's per-node label guards from the genuine bounded source
||| classification. The native first return, not a chosen word, is the member.
public export
0 r254FirstReturnWordMember :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises safe) ->
  Elem (o19ActionWord (blockSwapTrace first)) (r253WordRuns (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 2)
    (finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation (blockSwapWholeDerivation first))) (o19ActionWord r252TripleTape))
r254FirstReturnWordMember {swap} {safe} first = r253CrossingWordFold
  (blockCrossingLabels (blockSwapWholeDerivation first)) (everyCrossingUsesSelectedBlocks (blockSwapWholeDerivation first))
  (r254LifeBy r45NameEq 1) (r254LifeBy r45NameEq 2)
  (approve (decomposedBlock r252TripleBlocks (actorLeft swap) (safetyLeftInOrder safe)) 1
    (fst (r254TripleFirstOwners swap)) (\same => case same of Refl impossible))
  (approve (decomposedBlock r252TripleBlocks (actorRight swap) (safetyRightInOrder safe)) 2
    (snd (r254TripleFirstOwners swap)) (\same => case same of Refl impossible))
  where
    0 approve : {actor : Nat} ->
      (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r252TripleTape) ->
      (expected : Nat) -> actor = expected -> Not (expected = 0) ->
      (i : Nat) -> LT i (actorBlockTransitionCount block) -> (label : Action Nat R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value (transitionCount (traceBeforeBlock block) + i) r252TripleTape = Just label ->
      r254LifeBy r45NameEq expected label = True
    approve block expected owner nonzero i bound label observed = case r254TripleBoundedClass block i bound label observed of
      Left (lifecycle, actorIs) => r254LifeByApprove r45NameEq expected label (lifecycle, trans actorIs owner)
      Right (_, actorIsZero, _) => void (nonzero (trans (sym owner) actorIsZero))
