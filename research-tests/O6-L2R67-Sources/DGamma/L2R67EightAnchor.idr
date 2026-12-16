module DGamma.L2R67EightAnchor

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R24PhysicalRelease
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31EpisodePhases
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ProductionCut
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Anchor
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R4OrdinalObservation
import DGamma.L2R53BaseTotal
import DGamma.L2R53CanonicalCall
import DGamma.L2R53NativePublisher
import DGamma.L2R53PrefixTotal
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54LastRoot
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFive
import DGamma.L2R54ReturnedRootFiveBase
import DGamma.L2R5RootCatalog
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ArrivalTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R66AttachReturnedEpisode
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67ChildSevenOverlap
import DGamma.L2R67EightCatalogRow
import DGamma.L2R67EightReleaseHit
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67WholeChildSeven
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Compute key-forcedness and the attained exclusive anchor on the actual
||| whole scanner. The immediately preceding native hit bounds the maximum
||| even if earlier roots contributed further release observations.
export
0 eightAnchor : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive))
     (locatedActionOrdinal (wholeEightOccurrence returned life positive)) = True,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive))
     (locatedActionOrdinal (wholeEightOccurrence returned life positive)) =
       Just (locatedActionOrdinal (wholeEightOccurrence returned life positive)),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive))
     (locatedActionOrdinal (wholeEightOccurrence returned life positive)))
eightAnchor returned life positive = consume (nativeTrailOfChain (wholeAttachmentTape returned life positive))
  (locatedActionOrdinal (wholeEightOccurrence returned life positive))
  (eightCatalogRow returned life positive) (eightReleaseHit returned life positive)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 consume : {first, last : St} -> {run : Transitions first last} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (ordinal : Nat) -> (0 row : Elem (MkRootCatalogEntry ordinal 8 (publishingRoot True)) (scanRootCatalog 0 trail)) ->
      (slot : Nat ** (S slot = ordinal, Elem slot (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publishingRoot True) 0 ordinal trail))) ->
      (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail ordinal = True,
       anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail ordinal = Just ordinal,
       ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail ordinal)
    consume trail ordinal row (slot ** (adjacent, hit)) =
      replace {p = \n => (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail n = True,
        anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail n = Just n,
        ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail n)} adjacent
        (case adjacentHitForcesAndAttains (fst fixtureDictionaries) (snd fixtureDictionaries)
          trail slot 8 (publishingRoot True) atCut inScan of
          (anchor, forced) => (seedForcedByScannedHit (fst fixtureDictionaries) (snd fixtureDictionaries) trail
            (MkRootCatalogEntry (S slot) 8 (publishingRoot True)) atCut slot inScan, anchor, forced))
      where
        0 atCut : Elem (MkRootCatalogEntry (S slot) 8 (publishingRoot True)) (scanRootCatalog 0 trail)
        atCut = replace {p = \n => Elem (MkRootCatalogEntry n 8 (publishingRoot True)) (scanRootCatalog 0 trail)} (sym adjacent) row

        0 inScan : Elem slot (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publishingRoot True) 0 (S slot) trail)
        inScan = replace {p = \n => Elem slot (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publishingRoot True) 0 n trail)} (sym adjacent) hit
