module DGamma.L2R70EpisodeEndExternal

import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R42Presentations
import DGamma.L2R53Publisher
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner
import DGamma.L2R70SkipFreshHistory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Keep the final native Root8 input at the end of both independently
||| checked histories, classifying every preceding internal edge.
export
0 episodeEndExternal : {l, r : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {lp, rp : Fiber Nat Bool (\_ => Unit) Unit String} ->
  (left : ReleasedEpisode l lp) -> (right : ReleasedEpisode r rp) ->
  (leftEight : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released left)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released left))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  (rightEight : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (MkSystemState (releaseWorld (released right)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released right))))
    (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  SameExternalOrchestration (fst fixtureDictionaries)
    (appendTransitions (freshRootHistory left) (rootEightTape leftEight))
    (appendTransitions (freshRootHistory right) (rootEightTape rightEight))
episodeEndExternal left right leftEight rightEight = skipFreshHistory left (rootEightTape leftEight)
  (reverseExternalMatching (skipFreshHistory right (rootEightTape rightEight) (reverseExternalMatching eight)))
  where
    0 eight : SameExternalOrchestration (fst fixtureDictionaries) (rootEightTape leftEight) (rootEightTape rightEight)
    eight = MatchExternalInput (OInsert 8 Root (publishingRoot True))
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True)) OInsertTag
        (earlyApplicationChecked leftEight)) NoTransitions (RootInsertStep Refl)
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True)) OInsertTag
        (earlyApplicationChecked rightEight)) NoTransitions (RootInsertStep Refl)
      Refl Refl SameExternalOrchestrationEnd
