module DGamma.L2R66WholeForcedPhasesObligation

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase

import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R44SourceChoice
import DGamma.L2R53Publisher
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source

import DGamma.L2R54ReturnedRootFive
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66AttachReturnedEpisode

import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember

import DGamma.L2R65OwnerArrival
import DGamma.L2R65ArrivalTape
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R65RootEightTape
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R32ProductionCut
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66WholeEightBarrier

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| TYPE ONLY: every catalog root that the native scan classifies as
||| forced on this complete indexed trace needs its phase on that same
||| trail. Parameters avoid reducing the closed R54/C21 proof package. The returned-base phases and whole-tape Root8 placement do not
||| imply this family. No inhabitant is declared here.
public export
0 WholeForcedPhasesObligation : Type
WholeForcedPhasesObligation =
  (returned : CanonicalReleaseReturn publishingReadySource) ->
  (0 called : normalizeCanonicalRelease publishingReadySource = Just returned) ->
  (publisher : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd publisher) (pubCell publisher)) ->
  family (nativeTrailOfChain (wholeAttachmentTape returned publisher positive))
  where
    0 family : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {tape : Transitions first last} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) -> Type
    family trail = (entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
      (0 member : Elem entry (scanRootCatalog 0 trail)) ->
      (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal entry)) ->
      ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) trail entry
