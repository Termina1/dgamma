module DGamma.L2R67ReturnedReleaseWord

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

||| Inspect the actual returned itinerary, with Child2 retained and
||| placed before the held Child1. This computes a word, not equality of
||| proof-bearing route objects or a replay onto another release base.
export
0 returnedReleaseWord : (returned : CanonicalReleaseReturn publishingReadySource) ->
  case returned of
    (actor ** actual) => rankedActors (rankedPeers (computedWord actual)) ++ [actor] = [2,1]
returnedReleaseWord (actor ** actual) = trans (cong (++ [actor]) peersRead) (cong (\n => [2,n]) held)
  where
    0 held : actor = 1
    held = returnedHeldOne (actor ** actual)

    0 notHeld : Not (the Nat 2 = actor)
    notHeld equal = absurd (trans equal held)

    0 addLast : (entries : List Nat) -> length (entries ++ [actor]) = S (length entries)
    addLast [] = Refl
    addLast (_ :: rest) = cong S (addLast rest)

    0 width : length (rankedActors (rankedPeers (computedWord actual))) = 1
    width = cong pred (trans (sym (addLast (rankedActors (rankedPeers (computedWord actual)))))
      (sym (releaseOrderLength (anchoredReleaseScript actor (computedWord actual)))))

    0 retained : Elem 2 (rankedActors (rankedPeers (computedWord actual)))
    retained = returnedOrderMember (rankProgram (rankedPeers (computedWord actual)))
      (otherMemberAfterPick (anchorOccurrence (computedWord actual)) notHeld (There Here))

    0 singleton : (seen : List Nat) -> (0 count : length seen = 1) -> (0 found : Elem 2 seen) -> seen = [2]
    singleton [] count found = absurd found
    singleton [_] count Here = Refl
    singleton [_] count (There none) = absurd none
    singleton (_ :: _ :: _) Refl found impossible

    0 peersRead : rankedActors (rankedPeers (computedWord actual)) = [2]
    peersRead = singleton (rankedActors (rankedPeers (computedWord actual))) width retained
