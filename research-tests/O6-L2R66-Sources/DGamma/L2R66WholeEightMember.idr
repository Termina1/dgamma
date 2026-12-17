module DGamma.L2R66WholeEightMember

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

import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65RootEightPlaced
import DGamma.L2R66ReturnedAttachmentQuiet
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightOrdinal

%default total
%unbound_implicits off

||| Whole-trace ATTACH membership at the ordinal of the very occurrence
||| used for earliest placement. No earlier-owner-lifecycle premise remains.
export
0 wholeEightMember : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (wholeAttachmentTape returned life positive) (OInsert 8 Root (publishingRoot True))
    (locatedActionOrdinal (wholeEightOccurrence returned life positive))
wholeEightMember returned life positive =
  replace {p = \n => AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (wholeAttachmentTape returned life positive) (OInsert 8 Root (publishingRoot True)) n}
    (sym (wholeEightOrdinal returned life positive))
    (replace {p = \tape => AttachedBundleOccurrence Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      tape (OInsert 8 Root (publishingRoot True))
      (transitionCount (returnedArrivalPrefix returned life (arrival episode)) +
        S (transitionCount (appendTransitions (childReleaseLead episode) (nativeRemovalPrefix (childRoute (released episode))))))}
      (sym (wholeBlockSplit returned life positive))
      (rootEightPlaced episode (returnedArrivalPrefix returned life (arrival episode))
        (returnedAttachmentQuiet returned life (arrival episode)) (rootEight positive)))
  where
    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive
