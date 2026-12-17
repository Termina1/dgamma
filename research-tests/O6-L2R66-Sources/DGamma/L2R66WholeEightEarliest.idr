module DGamma.L2R66WholeEightEarliest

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

import DGamma.L2R65RootEightTape
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66WholeEightPrefix

import DGamma.CP3
import DGamma.L2R66WholeAttachmentTape

import DGamma.L2R32ProductionCut
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightOccurrence

%default total
%unbound_implicits off

||| Root8 is earliest-compatible on the complete native tape, including
||| the common stem, returned route, actual publication and actual arrival.
export
0 wholeEightEarliest : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (wholeAttachmentTape returned life positive) 8 (publishingRoot True) (wholeEightOccurrence returned life positive)
wholeEightEarliest returned life positive = earliestByImmediateBarrier (fst fixtureDictionaries) (snd fixtureDictionaries)
  (wholeEightOccurrence returned life positive) (releaseTrueFree (releasedEpisode positive))
  (wholeEightBarrier returned life (releasedEpisode positive))
