module DGamma.L2R68WholeZeroPlacement

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32ReleasePhaseFrame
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
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67ReturnedReleaseFrame
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R68ArrivalControls
import DGamma.L2R68EpisodeProductionBarrier
import DGamma.L2R68PlaceCheckedRootAtSplit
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

||| Root0 is the literal initial edge of the shared native stem, kept
||| through the actual returned release path and attached continuation.
export
0 wholeZeroPlacement : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (occ : LocatedActionOccurrence (OInsert 0 Root (siblingProgram [0,1,2])) (wholeAttachmentTape returned life positive) **
    (locatedActionOrdinal occ = 0,
     DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
       (wholeAttachmentTape returned life positive) 0 (siblingProgram [0,1,2]) occ))
wholeZeroPlacement (actor ** actual) life positive = finish tail (wholeAttachmentTape (actor ** actual) life positive)
  (trans (cong (\run => appendTransitions (appendTransitions run route) continuation) (sym parentStemAsPrefix))
    (sym (wholeOverSameBase (actor ** actual) life positive)))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 stemTail : Transitions (siblingState 1) (siblingState 10)
    stemTail = MoreTransitions (siblingEdge 1) ( MoreTransitions (siblingEdge 2) ( MoreTransitions (siblingEdge 3) ( MoreTransitions (siblingEdge 4) (
      MoreTransitions (siblingEdge 5) ( MoreTransitions (siblingEdge 6) ( MoreTransitions (siblingEdge 7) ( MoreTransitions (siblingEdge 8) (
        MoreTransitions (siblingEdge 9) NoTransitions))))))))

    0 route : Transitions (siblingState 10) (canonicalDestination publishingReadySource (actor ** actual))
    route = releaseRouteTrace (reorderedRoute (nativeReturn actual))

    0 continuation : Transitions (canonicalDestination publishingReadySource (actor ** actual)) (earlyApplicationFinal (rootEight positive))
    continuation = wholeAfterBase (actor ** actual) life positive

    0 tail : Transitions (siblingState 1) (earlyApplicationFinal (rootEight positive))
    tail = appendTransitions (appendTransitions stemTail route) continuation

    0 finish : {end : St} -> (rest : Transitions (siblingState 1) end) -> (run : Transitions (siblingState 0) end) ->
      (0 exact : MoreTransitions (siblingEdge 0) rest = run) ->
      (occ : LocatedActionOccurrence (OInsert 0 Root (siblingProgram [0,1,2])) run **
        (locatedActionOrdinal occ = 0,
         DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
           run 0 (siblingProgram [0,1,2]) occ))
    finish rest run exact =
      (birth ** (Refl, earliestByImmediateBarrier (fst fixtureDictionaries) (snd fixtureDictionaries) birth Refl AtProductionOrigin))
      where
        0 birth : LocatedActionOccurrence (OInsert 0 Root (siblingProgram [0,1,2])) run
        birth = MkLocatedActionOccurrence (siblingState 0) (siblingState 1) NoTransitions (siblingEdge 0) rest Refl exact
