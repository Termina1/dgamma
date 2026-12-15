module DGamma.R254TripleBlockOccurrenceClass

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253ReturnedBodyGrammar
import DGamma.R254LegacyBlockEdgeClass
import DGamma.R254OwnedOrYielded
import DGamma.R254TripleOwnedRead

%default total
%unbound_implicits off

||| Inspect ActorLifecycleOnly on the very source block, ruling out child
||| controls by original reads and nonempty attachments by keylessness.
||| The registration branch still reports the actual source ordinal.
public export
0 r254TripleBlockOccurrenceClass :
  {actor : Nat} ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r252TripleTape) ->
  {label : Action Nat R45Key R45Value Unit String} -> (origin : LocatedActionOccurrence label r252TripleTape) ->
  OccursIn (locatedTransition origin) (actorBlockTrace block) ->
  Either (isLifecycleAction label = True, actionOwner label = actor)
    (label = OInsert 3 (ChildOf 0) r45Child, actor = 0, locatedActionOrdinal origin = 4)
r254TripleBlockOccurrenceClass {actor} block {label} origin member =
  r254TripleOwnedRead actor (locatedActionOrdinal origin) label
    (rawClosingActionAtLocated Nat R45Key Unit String R45Value r252TripleTape label origin)
    (replace {p = R254OwnedOrYielded actor} (locatedAction origin)
      (r254LegacyBlockEdgeClass block (fst (r253ReturnedBodyGrammar
        (identityActionRegistrationReplayCorrespondence r252TripleTape) block)) (locatedTransition origin) member))
