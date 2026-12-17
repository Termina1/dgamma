module DGamma.R254CrossingClassifications

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape

%default total
%unbound_implicits off

||| Evidence indexed by the exact adjacent-node spine, with separate
||| classifications pinned to both labels and original positions per node.
public export
0 R254CrossingClassifications :
  {first, currentEnd, targetEnd : SystemState Nat R45Key R45Value Unit String} ->
  {current : Transitions first currentEnd} -> {target : Transitions first targetEnd} ->
  {leftActor, rightActor : Nat} ->
  {leftBlock : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq leftActor r252TripleTape} ->
  {rightBlock : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq rightActor r252TripleTape} ->
  {origins : ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape current} ->
  {chain : FiniteAdjacentSwapDerivation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq current target} ->
  {positions : List (Nat, Nat)} ->
  DerivationCrossesBlockPositions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    r252TripleTape leftBlock rightBlock origins chain positions -> Type
R254CrossingClassifications BlockCrossingsDone = Unit
R254CrossingClassifications {leftActor} {rightActor} {leftBlock} {rightBlock}
    (BlockCrossingsStep {leftPosition} {rightPosition} current prior left right tail orientation diamond result target
      rest origins leftLabel rightLabel positions crossed) =
  (Either (isLifecycleAction (transitionAction left) = True, actionOwner (transitionAction left) = leftActor)
     (transitionAction left = OInsert 3 (ChildOf 0) r45Child, leftActor = 0,
      transitionCount (traceBeforeBlock leftBlock) + leftPosition = 4),
   Either (isLifecycleAction (transitionAction right) = True, actionOwner (transitionAction right) = rightActor)
     (transitionAction right = OInsert 3 (ChildOf 0) r45Child, rightActor = 0,
      transitionCount (traceBeforeBlock rightBlock) + rightPosition = 4),
   R254CrossingClassifications crossed)
