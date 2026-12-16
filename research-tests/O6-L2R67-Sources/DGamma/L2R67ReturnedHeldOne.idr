module DGamma.L2R67ReturnedHeldOne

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

||| Read the checked return's held actor from its own pick membership
||| and original source overlap. Child2 declares only False, so cannot
||| witness the True overlap. No selector normalization is used here.
export
0 returnedHeldOne : (returned : CanonicalReleaseReturn publishingReadySource) -> DPair.fst returned = 1
returnedHeldOne (actor ** actual) = identify actor (pickedSourceMember (anchorOccurrence (computedWord actual)))
  (blockedKey actual) (sourceBlocker actual)
  where
    0 incompatible : (key : Bool) -> (0 first : Elem key [False]) -> (0 second : Elem key [True]) -> Void
    incompatible False first (There absent) = absurd absent
    incompatible True (There absent) second = absurd absent

    0 identify : (held : Nat) -> (0 picked : Elem held [1,2]) -> (key : Bool) ->
      (fiber : Fiber Nat Bool (\_ => Unit) Unit String **
        (lookupFiber @{fst fixtureDictionaries} held (registry (siblingState 10)) = Just fiber,
         Elem key (dependencies (componentProvisions (fiberComponent fiber))),
         Elem key (dependencies (componentProvisions (publishingRoot True))))) -> held = 1
    identify _ Here key overlap = Refl
    identify _ (There Here) key (fiber ** (found, childNeeds, rootNeeds)) = absurd
      (incompatible key (replace {p = \cell => Elem key (dependencies (componentProvisions (fiberComponent cell)))}
        (justInjective (trans (sym found) (fst (snd (snd preRemovalSiblings))))) childNeeds) rootNeeds)
    identify _ (There (There absent)) key overlap = absurd absent
