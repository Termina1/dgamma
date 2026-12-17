module DGamma.L2R67ReturnedReleaseFrame

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ProductionCut
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32RemovalCatalog
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R41ReleaseRoster
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Anchor
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R42RosterOrder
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

||| Read the already-reached release frame at cut 12. The held actor,
||| overlap, order and native release come from the returned packet's own
||| certified fields; no selection/equality to the old route is needed.
export
0 returnedReleaseFrame : (returned : CanonicalReleaseReturn publishingReadySource) ->
  RoutedReleasePhaseFrame Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4
    (publishingRoot True) [(5, publishingRoot False)] (canonicalWhole publishingReadySource returned) 12
returnedReleaseFrame (actor ** actual) = replace
  {p = RoutedReleasePhaseFrame Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4
    (publishingRoot True) [(5, publishingRoot False)] (canonicalWhole publishingReadySource (actor ** actual))}
  physical (readOverlap (sourceBlocker actual))
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    0 source : Cells
    source = registry (siblingState 10)

    0 held : ReadyLeaf Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 0 actor source
    held = readyAtReleasePick (anchorOccurrence (computedWord actual)) (sourceRoster publishingReadySource)

    0 physical : transitionCount (ownerRosterTape siblingParentStem) +
      length (rankedActors (rankedPeers (computedWord actual)) ++ [actor]) = 12
    physical = trans (cong (\n => n + length (rankedActors (rankedPeers (computedWord actual)) ++ [actor]))
      (trans (cong transitionCount parentStemAsPrefix) Refl))
      (cong (10 +) (sym (releaseOrderLength (anchoredReleaseScript actor (computedWord actual)))))

    0 readOverlap : (fiber : Fiber Nat Bool (\_ => Unit) Unit String **
      (lookupFiber @{fst fixtureDictionaries} actor source = Just fiber,
       Elem (blockedKey actual) (dependencies (componentProvisions (fiberComponent fiber))),
       Elem (blockedKey actual) (dependencies (componentProvisions (publishingRoot True))))) ->
      RoutedReleasePhaseFrame Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4
        (publishingRoot True) [(5, publishingRoot False)] (canonicalWhole publishingReadySource (actor ** actual))
        (transitionCount (ownerRosterTape siblingParentStem) + length (rankedActors (rankedPeers (computedWord actual)) ++ [actor]))
    readOverlap (fiber ** (found, shared, rootNeeds)) = frameOnReachedRelease (fst fixtureDictionaries) (snd fixtureDictionaries)
      0 actor 4 (publishingRoot True) () source (rankedActors (rankedPeers (computedWord actual))) siblingParentStem held
      (reorderReadyRoster (rankProgram (rankedPeers (computedWord actual)))
        (remainingReadyRoster (anchorOccurrence (computedWord actual)) (sourceRoster publishingReadySource)))
      (\seen => pickedMissingChosen (anchorOccurrence (computedWord actual)) (rosterDistinctWord (sourceRoster publishingReadySource))
        (originalOrderMember (rankProgram (rankedPeers (computedWord actual))) seen))
      (blockedKey actual) (replace {p = \cell => Elem (blockedKey actual) (dependencies (componentProvisions (fiberComponent cell)))}
        (justInjective (trans (sym found) (leafFound held))) shared) rootNeeds (reorderedRoute (nativeReturn actual))
