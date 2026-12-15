module DGamma.R254ReachedBlockLifeBy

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
import DGamma.R253SegmentOccurrence
import DGamma.R254LegacyBlockEdgeClass
import DGamma.R254LifeBy
import DGamma.R254LifeByApprove
import DGamma.R254LocateMember
import DGamma.R254TripleOwnedRead

%default total
%unbound_implicits off

||| Only owner zero can have a yielded edge in an R252-origin block.
||| Closure under returned bodies uses authentic edge origins, not a row
||| test in an independently stipulated reached state.
public export
0 r254ReachedBlockLifeBy :
  {initial, final, before, afterState : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  (origins : ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape) ->
  {actor : Nat} -> Not (actor = 0) ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor tape) ->
  (step : Transition before afterState) -> OccursIn step (actorBlockTrace block) ->
  r254LifeBy r45NameEq actor (transitionAction step) = True
r254ReachedBlockLifeBy origins {actor} nonzero block step hit =
  atOrigin (replayActionOrigin origins (r253SegmentOccurrence (traceBeforeBlock block) (actorBlockTrace block)
    (traceAfterBlock block) (blockDecomposition block) (r254LocateMember (actorBlockTrace block) step hit)))
  where
    0 atOrigin : LocatedActionOccurrence (transitionAction step) r252TripleTape ->
      r254LifeBy r45NameEq actor (transitionAction step) = True
    atOrigin origin = case r254TripleOwnedRead actor (locatedActionOrdinal origin) (transitionAction step)
      (rawClosingActionAtLocated Nat R45Key Unit String R45Value r252TripleTape (transitionAction step) origin)
      (r254LegacyBlockEdgeClass block (fst (r253ReturnedBodyGrammar origins block)) step hit) of
        Left life => r254LifeByApprove r45NameEq actor (transitionAction step) life
        Right (_, licensor, _) => void (nonzero licensor)
