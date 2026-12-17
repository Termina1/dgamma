module DGamma.L2R67WholeKeySeeds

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
import DGamma.L2R67EightAnchor
import DGamma.L2R67EightPhysicalSlot
import DGamma.L2R67FourKeySeed
import DGamma.L2R67FrameAnchorRead
import DGamma.L2R67KeylessReleaseScan
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedBaseCatalog
import DGamma.L2R67ReturnedFiveKeySeed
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

||| Distinguish the actual key seeds from ordinal closure on all five
||| generated rows: Root5 has its own hit, Root6 is only barrier-forced.
export
0 wholeKeySeeds : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  map (\entry => (catalogRoot entry, keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries)
    (nativeTrailOfChain (wholeAttachmentTape returned life positive)) (catalogOrdinal entry)))
    (scanRootCatalog 0 (nativeTrailOfChain (wholeAttachmentTape returned life positive))) =
  [(0, False), (4, True), (5, True), (6, False), (8, True)]
wholeKeySeeds returned life positive = classify (nativeTrailOfChain (wholeAttachmentTape returned life positive))
  (wholeCatalog returned life positive) (fst (zeroRootQuiet returned life positive)) (fourKeySeed returned life positive)
  five (fst (sixAnchorRead returned life positive)) (locatedActionOrdinal (wholeEightOccurrence returned life positive))
  (eightPhysicalSlot returned life positive) (fst (eightAnchor returned life positive))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Row : Type
    Row = RootCatalogEntry Nat Bool Unit String (\_ => Unit)

    rows : List Row
    rows = [MkRootCatalogEntry 0 0 (siblingProgram [0,1,2]), MkRootCatalogEntry 12 4 (publishingRoot True),
     MkRootCatalogEntry 13 5 (publishingRoot False), MkRootCatalogEntry 18 6 yieldingOwner,
     MkRootCatalogEntry 24 8 (publishingRoot True)]

    0 base : Transitions (siblingState 0) (canonicalDestination publishingReadySource returned)
    base = canonicalWhole publishingReadySource returned

    0 suffix : Transitions (canonicalDestination publishingReadySource returned) (earlyApplicationFinal (rootEight positive))
    suffix = wholeAfterBase returned life positive

    0 five : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries)
      (nativeTrailOfChain (wholeAttachmentTape returned life positive)) 13 = True
    five = trans (cong (\run => keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain run) 13)
      (wholeOverSameBase returned life positive))
      (trans (nativePrefixKeyForce (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot False)
        (nativeTrailOfChain base) (nativeTrailOfChain suffix) (nativeTrailOfChain (appendTransitions base suffix)) 13
        (replace {p = LT 13} (sym (returnedBaseLength returned)) reflexive)) (returnedFiveKeySeed returned))

    0 evaluate : (read : Nat -> Bool) -> (0 z : read 0 = False) -> (0 f : read 12 = True) -> (0 v : read 13 = True) ->
      (0 s : read 18 = False) -> (0 e : read 24 = True) ->
      map (\item => (catalogRoot item, read (catalogOrdinal item))) rows = [(0, False), (4, True), (5, True), (6, False), (8, True)]
    evaluate read z f v s e = rewrite z in rewrite f in rewrite v in rewrite s in rewrite e in Refl

    0 classify : {a, b : St} -> {run : Transitions a b} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 exact : scanRootCatalog 0 trail = rows) ->
      (0 z : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 0 = False) ->
      (0 f : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 12 = True) ->
      (0 v : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 13 = True) ->
      (0 s : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail 18 = False) ->
      (slot : Nat) -> (0 at24 : slot = 24) -> (0 e : keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail slot = True) ->
      map (\item => (catalogRoot item, keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal item)))
        (scanRootCatalog 0 trail) = [(0, False), (4, True), (5, True), (6, False), (8, True)]
    classify trail exact z f v s slot at24 e = trans
      (cong (map (\item => (catalogRoot item, keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal item)))) exact)
      (evaluate (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail) z f v s
        (trans (cong (keyForcedOrdinal (fst fixtureDictionaries) (snd fixtureDictionaries) trail) (sym at24)) e))
