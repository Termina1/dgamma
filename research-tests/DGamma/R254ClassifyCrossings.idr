module DGamma.R254ClassifyCrossings

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254CrossingClassifications
import DGamma.R254TripleNodeClass
import Data.List.Elem
import Data.Nat

%default total
%unbound_implicits off

||| Supply both node classifications using each certified pair's bounds.
public export
0 r254ClassifyCrossings :
  {first, currentEnd, targetEnd : SystemState Nat R45Key R45Value Unit String} ->
  {current : Transitions first currentEnd} -> {target : Transitions first targetEnd} ->
  {leftActor, rightActor : Nat} ->
  {leftBlock : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq leftActor r252TripleTape} ->
  {rightBlock : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq rightActor r252TripleTape} ->
  {origins : ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape current} ->
  {chain : FiniteAdjacentSwapDerivation Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq current target} ->
  {positions : List (Nat, Nat)} ->
  (labelled : DerivationCrossesBlockPositions Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    r252TripleTape leftBlock rightBlock origins chain positions) ->
  ((i, j : Nat) -> Elem (i, j) positions ->
    (LT i (actorBlockTransitionCount leftBlock), LT j (actorBlockTransitionCount rightBlock))) ->
  R254CrossingClassifications labelled
r254ClassifyCrossings BlockCrossingsDone bound = ()
r254ClassifyCrossings {leftBlock} {rightBlock}
    (BlockCrossingsStep {leftPosition} {rightPosition} current prior left right tail orientation diamond result target
      rest origins leftLabel rightLabel positions crossed) bound =
  (r254TripleNodeClass leftBlock leftPosition (fst (bound leftPosition rightPosition Here)) leftLabel,
   r254TripleNodeClass rightBlock rightPosition (snd (bound leftPosition rightPosition Here)) rightLabel,
   r254ClassifyCrossings crossed (\i, j, hit => bound i j (There hit)))
