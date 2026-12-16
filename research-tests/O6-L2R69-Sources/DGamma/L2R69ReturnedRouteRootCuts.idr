module DGamma.L2R69ReturnedRouteRootCuts

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32RemovalCatalog
import DGamma.L2R32RouteBirths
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
import DGamma.L2R69RoutedLeafCutFacts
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

||| Native cut facts on the actual returned route, indexed by its own
||| selected leaf, intervening releases and terminal checked roots.
export
0 returnedRouteRootCuts : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (0 site : Transitions (siblingState 0) (siblingState 10)) ->
  NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) site
    (releaseRouteTrace (reorderedRoute (nativeReturn (DPair.snd returned))))
returnedRouteRootCuts (actor ** actual) site = readOverlap (sourceBlocker actual)
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    0 source : Cells
    source = registry (siblingState 10)

    0 held : ReadyLeaf Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 0 actor source
    held = readyAtReleasePick (anchorOccurrence (computedWord actual)) (sourceRoster publishingReadySource)

    0 readOverlap : (fiber : Fiber Nat Bool (\_ => Unit) Unit String **
      (lookupFiber @{fst fixtureDictionaries} actor source = Just fiber,
       Elem (blockedKey actual) (dependencies (componentProvisions (fiberComponent fiber))),
       Elem (blockedKey actual) (dependencies (componentProvisions (publishingRoot True))))) ->
      NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) site
        (releaseRouteTrace (reorderedRoute (nativeReturn actual)))
    readOverlap (fiber ** (found, shared, rootNeeds)) = routedLeafCutFacts (fst fixtureDictionaries) (snd fixtureDictionaries)
      0 actor 4 (publishingRoot True) () source site (rankedActors (rankedPeers (computedWord actual)))
      (leafFiber held) (blockedKey actual) rootNeeds
      (replace {p = \cell => Elem (blockedKey actual) (dependencies (componentProvisions (fiberComponent cell)))}
        (justInjective (trans (sym found) (leafFound held))) shared) (reorderedRoute (nativeReturn actual))
      (splitLastRoutedLeaf (fst fixtureDictionaries) (snd fixtureDictionaries) 0 actor () source
        (rankedActors (rankedPeers (computedWord actual))) held
        (reorderReadyRoster (rankProgram (rankedPeers (computedWord actual)))
          (remainingReadyRoster (anchorOccurrence (computedWord actual)) (sourceRoster publishingReadySource)))
        (\seen => pickedMissingChosen (anchorOccurrence (computedWord actual)) (rosterDistinctWord (sourceRoster publishingReadySource))
          (originalOrderMember (rankProgram (rankedPeers (computedWord actual))) seen))
        (installedAtTraceEnd (ownerInstalled siblingParentStem)) (reorderedRoute (nativeReturn actual)))
