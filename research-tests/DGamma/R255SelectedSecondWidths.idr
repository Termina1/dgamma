module DGamma.R255SelectedSecondWidths

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254ActualReturnWord
import DGamma.R254FilteredBlockWidth
import DGamma.R254FirstReturnLabelWord
import DGamma.R254LifeBy
import DGamma.R254ReachedBlockLifeBy
import DGamma.R255TripleSecondOwners
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The two exact safety-selected blocks of the second move have width
||| two. The proof uses the real first return's word and origins; it does
||| not identify its dependent block-selection witnesses with literals.
public export
0 r255SelectedSecondWidths :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {firstSwap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  {firstSafe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises} ->
  (first : OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq firstSwap
    r252TripleTape r252TripleBlocks premises firstSafe) ->
  {swap : AdjacentActorOrderSwap Nat [0,3,2,1,4] [0,3,2,4,1]} ->
  (safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)) ->
  (actorBlockTransitionCount (decomposedBlock (blockSwapBlocks first) (actorLeft swap) (safetyLeftInOrder safe)) = 2,
   actorBlockTransitionCount (decomposedBlock (blockSwapBlocks first) (actorRight swap) (safetyRightInOrder safe)) = 2)
r255SelectedSecondWidths first {swap} safe =
  (width (decomposedBlock (blockSwapBlocks first) (actorLeft swap) (safetyLeftInOrder safe)) 1
    (fst (r255TripleSecondOwners swap)) (\same => case same of Refl impossible) Refl,
   width (decomposedBlock (blockSwapBlocks first) (actorRight swap) (safetyRightInOrder safe)) 4
    (snd (r255TripleSecondOwners swap)) (\same => case same of Refl impossible) Refl)
  where
    0 width : {actor : Nat} ->
      (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor (blockSwapTrace first)) ->
      (expected : Nat) -> actor = expected -> Not (expected = 0) ->
      length (filter (r254LifeBy r45NameEq expected) r254FirstReturnLabelWord) = 2 ->
      actorBlockTransitionCount block = 2
    width block expected owner nonzero counted = trans (r254FilteredBlockWidth block
      (r254ReachedBlockLifeBy (blockSwapOccurrenceCorrespondence first) (\same => nonzero (trans (sym owner) same)) block))
      (trans (cong (\n => length (filter (r254LifeBy r45NameEq n) (o19ActionWord (blockSwapTrace first)))) owner)
        (trans (cong (\labels => length (filter (r254LifeBy r45NameEq expected) labels)) (r254ActualReturnWord first)) counted))
