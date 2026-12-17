module DGamma.R254SelectedSourceWidths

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
import DGamma.R254FilteredBlockWidth
import DGamma.R254LifeBy
import DGamma.R254OriginalActionWord
import DGamma.R254ReachedBlockLifeBy
import DGamma.R254TripleFirstOwners
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Both source widths are two, obtained by physical lifetime counting on
||| the exact safety-selected blocks, without converting their memberships.
public export
0 r254SelectedSourceWidths :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {swap : AdjacentActorOrderSwap Nat [0,3,1,2,4] [0,3,2,1,4]} ->
  (safe : AdjacentActorSwapSafety Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq swap
    r252TripleTape r252TripleBlocks premises) ->
  (actorBlockTransitionCount (decomposedBlock r252TripleBlocks (actorLeft swap) (safetyLeftInOrder safe)) = 2,
   actorBlockTransitionCount (decomposedBlock r252TripleBlocks (actorRight swap) (safetyRightInOrder safe)) = 2)
r254SelectedSourceWidths {swap} safe =
  (width (decomposedBlock r252TripleBlocks (actorLeft swap) (safetyLeftInOrder safe)) 1
    (fst (r254TripleFirstOwners swap)) (\same => case same of Refl impossible) countOne,
   width (decomposedBlock r252TripleBlocks (actorRight swap) (safetyRightInOrder safe)) 2
    (snd (r254TripleFirstOwners swap)) (\same => case same of Refl impossible) countTwo)
  where
    0 countOne : length (filter (r254LifeBy r45NameEq 1) (o19ActionWord r252TripleTape)) = 2
    countOne = rewrite r254OriginalActionWord in Refl

    0 countTwo : length (filter (r254LifeBy r45NameEq 2) (o19ActionWord r252TripleTape)) = 2
    countTwo = rewrite r254OriginalActionWord in Refl

    0 width : {actor : Nat} ->
      (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r252TripleTape) ->
      (expected : Nat) -> actor = expected -> Not (expected = 0) ->
      length (filter (r254LifeBy r45NameEq expected) (o19ActionWord r252TripleTape)) = 2 ->
      actorBlockTransitionCount block = 2
    width block expected owner nonzero counted = trans (r254FilteredBlockWidth block
      (r254ReachedBlockLifeBy (identityActionRegistrationReplayCorrespondence r252TripleTape)
        (\same => nonzero (trans (sym owner) same)) block))
      (trans (cong (\n => length (filter (r254LifeBy r45NameEq n) (o19ActionWord r252TripleTape))) owner) counted)
