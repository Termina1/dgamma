module DGamma.L2R67EarlierWholeAnchors

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedMaximum
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32PrefixCausality
import DGamma.L2R32ProductionCut
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R3ForcedClosure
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
import DGamma.L2R67FourKeySeed
import DGamma.L2R67FrameAnchorRead
import DGamma.L2R67KeylessReleaseScan
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedBaseCatalog
import DGamma.L2R67ReturnedReleaseFrame
import DGamma.L2R67SingletonRemoval
import DGamma.L2R67SixAnchorRead
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeBaseTerminalPhase
import DGamma.L2R67WholeCatalog
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R67ZeroRootQuiet
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R7Classifier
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

||| On the real extended scanner, all three older forced roots have
||| anchor 12. Use the actual returned frame and unchanged-prefix
||| causality, then the native eligible-row calculation for Root6.
export
0 earlierWholeAnchors : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 12 = Just 12,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 13 = Just 12,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 18 = Just 12)
earlierWholeAnchors returned life positive = (readEarlier 12 reflexive (lteAddRight 13 {m = 1}),
  readEarlier 13 (lteAddRight 12 {m = 1}) reflexive,
  trans (snd (sixAnchorRead returned life positive)) (readEarlier 13 (lteAddRight 12 {m = 1}) reflexive))
  where
    0 base : Transitions (siblingState 0) (canonicalDestination publishingReadySource returned)
    base = canonicalWhole publishingReadySource returned

    0 suffix : Transitions (canonicalDestination publishingReadySource returned) (earlyApplicationFinal (rootEight positive))
    suffix = wholeAfterBase returned life positive

    0 readEarlier : (ordinal : Nat) -> (0 afterRelease : LTE 12 ordinal) -> (0 beforeTail : LT ordinal 14) ->
      anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
        (nativeTrailOfChain (wholeAttachmentTape returned life positive)) ordinal = Just 12
    readEarlier ordinal afterRelease beforeTail =
      trans (cong (\run => anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain run) ordinal)
        (wholeOverSameBase returned life positive))
        (trans (nativePrefixAnchor (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
          (nativeTrailOfChain base) (nativeTrailOfChain suffix) (nativeTrailOfChain (appendTransitions base suffix)) ordinal
          (replace {p = LT ordinal} (sym (returnedBaseLength returned)) beforeTail))
          (frameAnchorRead (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (publishingRoot True)
            (returnedReleaseFrame returned) ordinal afterRelease))
