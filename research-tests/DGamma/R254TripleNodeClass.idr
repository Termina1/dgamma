module DGamma.R254TripleNodeClass

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254CrossingSourceMember
import DGamma.R254TripleBlockOccurrenceClass
import Data.Nat

%default total
%unbound_implicits off

||| The current label is classified at the replay's exact original edge,
||| not at a similarly labelled edge in a fixture-built window.
public export
0 r254TripleNodeClass :
  {actor : Nat} -> {start, end : SystemState Nat R45Key R45Value Unit String} ->
  {current : Transitions start end} ->
  {origins : ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape current} ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor r252TripleTape) ->
  (position : Nat) -> LT position (actorBlockTransitionCount block) ->
  {label : Action Nat R45Key R45Value Unit String} -> {ordinal : Nat} ->
  NodeCrossesSourceBlockPosition Nat R45Key Unit String R45Value r45NameEq r45KeyEq
    r252TripleTape current origins block position label ordinal ->
  Either (isLifecycleAction label = True, actionOwner label = actor)
    (label = OInsert 3 (ChildOf 0) r45Child, actor = 0, transitionCount (traceBeforeBlock block) + position = 4)
r254TripleNodeClass {origins} block position bound cross =
  case r254TripleBlockOccurrenceClass block (replayActionOrigin origins (currentNodeOccurrence cross))
         (r254CrossingSourceMember block position bound cross) of
    Left life => Left life
    Right (labelled, parent, absolute) => Right (labelled, parent, trans (sym (sourceNodeIsExactBlockPosition cross)) absolute)
