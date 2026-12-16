module DGamma.L2R67ReturnedBaseCatalog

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
import DGamma.L2R32RemovalCatalog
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

||| Native scanner inventory of the *returned* base: exact components
||| and physical slots, not the old original route or just a name word.
export
0 returnedBaseCatalog : (returned : CanonicalReleaseReturn publishingReadySource) ->
  scanRootCatalog 0 (nativeTrailOfChain (canonicalWhole publishingReadySource returned)) =
    [MkRootCatalogEntry 0 0 (siblingProgram [0,1,2]),
     MkRootCatalogEntry 12 4 (publishingRoot True), MkRootCatalogEntry 13 5 (publishingRoot False)]
returnedBaseCatalog (actor ** actual) = trans
  (nativeCatalogForReleaseSchedule (fst fixtureDictionaries) (snd fixtureDictionaries) (publishingRoot True)
    (ownerRosterTape siblingParentStem) (reorderedRoute (nativeReturn actual))
    (nativeTrailOfChain (canonicalWhole publishingReadySource (actor ** actual))))
  (trans (cong (\headRows => headRows ++ rootSpecCatalog boundary [(4, publishingRoot True), (5, publishingRoot False)]) stemRead)
    (cong (\n => MkRootCatalogEntry 0 0 (siblingProgram [0,1,2]) :: rootSpecCatalog n
      [(4, publishingRoot True), (5, publishingRoot False)]) exactBoundary))
  where
    0 boundary : Nat
    boundary = transitionCount (ownerRosterTape siblingParentStem) + length (rankedActors (rankedPeers (computedWord actual)) ++ [actor])

    0 stemRead : scanRootCatalog 0 (nativeTrailOfChain (ownerRosterTape siblingParentStem)) =
      [MkRootCatalogEntry 0 0 (siblingProgram [0,1,2])]
    stemRead = trans (cong (\run => scanRootCatalog 0 (nativeTrailOfChain run)) parentStemAsPrefix) Refl

    0 stemWidth : transitionCount (ownerRosterTape siblingParentStem) = 10
    stemWidth = trans (cong transitionCount parentStemAsPrefix) Refl

    0 exactBoundary : boundary = 12
    exactBoundary = trans (cong (\n => n + length (rankedActors (rankedPeers (computedWord actual)) ++ [actor])) stemWidth)
      (cong (10 +) (sym (releaseOrderLength (anchoredReleaseScript actor (computedWord actual)))))
