module DGamma.L2R67SixForcedPhase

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
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R32ProductionCut
import DGamma.L2R32QuietReachedCapital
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
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedBaseCatalog
import DGamma.L2R67ReturnedPhaseCut
import DGamma.L2R67SingletonRemoval
import DGamma.L2R67SixAnchorRead
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeBaseTerminalPhase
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

||| Root6 inherits the already-reached release phase of Root5 on this
||| *same* whole tape. This is barrier forcedness; not a new local child
||| release for Root6, nor ATTACH membership for its displaced birth.
export
0 sixForcedPhase : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (nativeTrailOfChain (wholeAttachmentTape returned life positive)) (MkRootCatalogEntry 18 6 yieldingOwner)
sixForcedPhase returned life positive = inherit (nativeTrailOfChain (wholeAttachmentTape returned life positive))
  (snd (sixAnchorRead returned life positive))
  (wholeBaseTerminalPhase returned life positive (MkRootCatalogEntry 13 5 (publishingRoot False)) (There Here))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 inherit : {a, b : St} -> {run : Transitions a b} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 same : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 18 =
        anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 13) ->
      (0 prior : ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        trail (MkRootCatalogEntry 13 5 (publishingRoot False))) ->
      ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        trail (MkRootCatalogEntry 18 6 yieldingOwner)
    inherit trail same
      (MkForcedRootPhase seed member earlier key actor start end lead core tail grammar split release action occurrence
        seen observation accepted owner precedes terminal anchor bounded) =
      MkForcedRootPhase seed member (transitive earlier (lteAddRight 13 {m = 5})) key actor start end lead core tail
        grammar split release action occurrence seen observation accepted owner precedes terminal (trans same anchor)
        (transitive bounded (lteAddRight 13 {m = 5}))
