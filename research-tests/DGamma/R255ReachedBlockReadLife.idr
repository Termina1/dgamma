module DGamma.R255ReachedBlockReadLife

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249LocatePhysicalRead
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254LifeBy
import DGamma.R254ReachedBlockLifeBy
import DGamma.R254ReadWithinBlock
import Data.Nat

%default total
%unbound_implicits off

||| Inspect a bounded physical read in a nonzero owner's actual block.
||| The selected edge carries the lifecycle guard, via genuine R252 origins.
public export
0 r255ReachedBlockReadLife :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  (origins : ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape) ->
  {actor : Nat} -> Not (actor = 0) ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor tape) ->
  (position : Nat) -> LT position (actorBlockTransitionCount block) ->
  (label : Action Nat R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value (transitionCount (traceBeforeBlock block) + position) tape = Just label ->
  r254LifeBy r45NameEq actor label = True
r255ReachedBlockReadLife origins {actor} nonzero block position bound label observed =
  case r249LocatePhysicalRead (actorBlockTrace block) position label
         (trans (sym (r254ReadWithinBlock block position bound)) observed) of
    (hit ** atPosition) =>
      trans (sym (cong (r254LifeBy r45NameEq actor) (locatedAction hit)))
        (r254ReachedBlockLifeBy origins nonzero block (locatedTransition hit) (o19LocatedMember hit))
