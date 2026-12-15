module DGamma.L2R67SixAnchorRead

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32PrefixCausality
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
import DGamma.L2R61ReturnedBaseLength
import DGamma.L2R64FalseObserver
import DGamma.L2R65ArrivalTape
import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner
import DGamma.L2R66AttachReturnedEpisode
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67AfterBaseCatalog
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67KeylessReleaseScan
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedBaseCatalog
import DGamma.L2R67SingletonRemoval
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeCatalog
import DGamma.L2R67WholeOverSameBase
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

||| On the real scanner, keyless Root6 is not a seed. Its anchor is the
||| same as Root5's: the only additional eligible row is itself and it
||| contributes nothing. In particular late Child7 cannot seed Root6.
export
0 sixAnchorRead : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries)
      (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 18 = False,
    anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
      (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 18 =
    anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
      (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 13)
sixAnchorRead returned life positive = finishRead (nativeTrailOfChain (wholeAttachmentTape returned life positive))
  (wholeCatalog returned life positive)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Row : Type
    Row = RootCatalogEntry Nat Bool Unit String (\_ => Unit)

    rows : List Row
    rows = [MkRootCatalogEntry 0 0 (siblingProgram [0,1,2]), MkRootCatalogEntry 12 4 (publishingRoot True),
     MkRootCatalogEntry 13 5 (publishingRoot False), MkRootCatalogEntry 18 6 yieldingOwner,
     MkRootCatalogEntry 24 8 (publishingRoot True)]

    0 readRows : (scan : Row -> List Nat) -> (0 silent : scan (MkRootCatalogEntry 18 6 yieldingOwner) = []) ->
      (any (\item => catalogOrdinal item == 18 && not (null (scan item))) rows = False,
       lastReleaseCut (concatMap scan (filter (\item => catalogOrdinal item <= 18) rows)) =
       lastReleaseCut (concatMap scan (filter (\item => catalogOrdinal item <= 13) rows)))
    readRows scan silent = (rewrite silent in Refl,
      cong lastReleaseCut (trans (cong (((scan (MkRootCatalogEntry 0 0 (siblingProgram [0,1,2])) ++
        scan (MkRootCatalogEntry 12 4 (publishingRoot True))) ++ scan (MkRootCatalogEntry 13 5 (publishingRoot False))) ++) silent)
        (appendNilRightNeutral ((scan (MkRootCatalogEntry 0 0 (siblingProgram [0,1,2])) ++
          scan (MkRootCatalogEntry 12 4 (publishingRoot True))) ++ scan (MkRootCatalogEntry 13 5 (publishingRoot False))))))

    0 finishRead : {a, b : St} -> {run : Transitions a b} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 exact : scanRootCatalog 0 trail = rows) ->
      (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 18 = False,
       anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 18 =
       anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 13)
    finishRead trail exact = replace {p = \inventory =>
      (any (\item => catalogOrdinal item == 18 && not (null (scan item))) inventory = False,
       lastReleaseCut (concatMap scan (filter (\item => catalogOrdinal item <= 18) inventory)) =
       lastReleaseCut (concatMap scan (filter (\item => catalogOrdinal item <= 13) inventory)))}
      (sym exact) (readRows scan (keylessReleaseScan (fst fixtureDictionaries) (snd fixtureDictionaries) yieldingOwner Refl 0 18 trail))
      where
        scan : Row -> List Nat
        scan item = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries)
          (catalogComponent item) 0 (catalogOrdinal item) trail
