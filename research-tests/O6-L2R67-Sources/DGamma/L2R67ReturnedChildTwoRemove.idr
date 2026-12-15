module DGamma.L2R67ReturnedChildTwoRemove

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
import DGamma.L2R34PreRemoval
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
import DGamma.L2R42Synthesis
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
import DGamma.L2R67ReturnedHeldOne
import DGamma.L2R67ReturnedReleaseWord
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

||| Locate Child2's actual checked Remove at physical cut 10 of the
||| returned tape. The itinerary observation only exposes its native head.
export
0 returnedChildTwoRemove : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (location : LocatedActionOccurrence (ORemove 2) (canonicalWhole publishingReadySource returned) **
    (actionBeforeState location = MkSystemState () (registry (siblingState 10)),
     locatedActionOrdinal location = 10,
     transitionTag (locatedTransition location) = ORemoveTag))
returnedChildTwoRemove (actor ** actual) = useWord (returnedReleaseWord (actor ** actual)) (reorderedRoute (nativeReturn actual))
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Route : List Nat -> St -> Type
    Route word end = ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
      word [(4, publishingRoot True), (5, publishingRoot False)] end

    0 result : {last : St} -> {word : List Nat} -> Route word last -> Type
    result route =
      (location : LocatedActionOccurrence (ORemove 2) (appendTransitions (ownerRosterTape siblingParentStem) (releaseRouteTrace route)) **
        (actionBeforeState location = MkSystemState () (registry (siblingState 10)),
         locatedActionOrdinal location = 10, transitionTag (locatedTransition location) = ORemoveTag))

    0 readHead : {last : St} -> (route : Route [2,1] last) -> result route
    readHead route = onReleaseHead result route (\checked, tail =>
      (MkLocatedActionOccurrence (MkSystemState () (registry (siblingState 10)))
        (MkSystemState () (deleteBinding @{fst fixtureDictionaries} 2 (registry (siblingState 10))))
        (ownerRosterTape siblingParentStem) (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 2) ORemoveTag checked)
        (releaseRouteTrace tail) Refl Refl ** (Refl, trans (cong transitionCount parentStemAsPrefix) Refl, Refl)))

    0 useWord : {word : List Nat} -> {last : St} -> (0 exact : word = [2,1]) ->
      (route : Route word last) -> result route
    useWord {last} exact = replace {p = \word => (route : Route word last) -> result route} (sym exact) readHead
