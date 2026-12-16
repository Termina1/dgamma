module DGamma.L2R66WholeEightBarrier

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

import DGamma.L2R53NativePublisher
import DGamma.Metatheory
import DGamma.L2R54PublicationTape
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ArrivalTape

import DGamma.L2R41ReleasePhase
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R66ReturnedArrivalPrefix

import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R65ChildBlocksBeforeRemove
import DGamma.L2R66WholeEightPrefix

%default total
%unbound_implicits off

||| The last-edge barrier on the entire history is the blocked source of
||| the real Child7 Remove. The empty root suffix of the release is indexed.
export
0 wholeEightBarrier : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (episode : ReleasedEpisode (pubEnd life) (pubCell life)) ->
  ProductionBirthBarrier (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
    (wholeEightPrefix returned life episode)
wholeEightBarrier returned life episode = onReleaseHead Claim (childRoute (released episode))
  (\removed, tail => onReleaseBoundary (\remainder => Claim (ReleaseStep 7 removed remainder)) tail
    (\_ => AfterProductionBarrier pre (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 7) ORemoveTag removed)
      (Left (childBlocksBeforeRemove (released episode)))))
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    before, after : SystemState Nat Bool (\_ => Unit) Unit String
    before = MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))
    after = MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode)))

    0 pre : Transitions (siblingState 0) before
    pre = appendTransitions (returnedArrivalPrefix returned life (arrival episode))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
        (earlyApplicationChecked (opening episode))) (childReleaseLead episode))

    0 Claim : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {value = \_ => Unit} {error = String}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (releaseWorld (released episode)) (releaseCells (released episode)) [7] [] after -> Type
    Claim route = ProductionBirthBarrier (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
      (appendTransitions pre (nativeRemovalPrefix route))
