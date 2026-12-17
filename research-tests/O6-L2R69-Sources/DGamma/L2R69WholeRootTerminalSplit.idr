module DGamma.L2R69WholeRootTerminalSplit

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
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
import DGamma.L2R54RootFourFrame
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
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner
import DGamma.L2R66AttachReturnedEpisode
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66RootBirthNames
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67EightPhysicalSlot
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R68ArrivalControls
import DGamma.L2R68CheckedRemoveRetired
import DGamma.L2R68OldRemoveInput
import DGamma.L2R68OldRootSource
import DGamma.L2R68RetiredOldRoot
import DGamma.L2R69ArrivalRootCuts
import DGamma.L2R69CheckedRootSingletonCuts
import DGamma.L2R69DispatchRootCut
import DGamma.L2R69LocatedSuffixCoordinate
import DGamma.L2R69NativeCutAppend
import DGamma.L2R69OwnerSixLeadRootlessCuts
import DGamma.L2R69PrefixFactForLocated
import DGamma.L2R69PublicationRootlessCuts
import DGamma.L2R69PublishedArrivalRootCuts
import DGamma.L2R69RemovalPrefixRootlessCuts
import DGamma.L2R69ReturnedArrivalRootCuts
import DGamma.L2R69ReturnedBaseRootCuts
import DGamma.L2R69ReturnedRouteRootCuts
import DGamma.L2R69RootEightTerminalCuts
import DGamma.L2R69RootlessCuts
import DGamma.L2R69RoutedLeafCutFacts
import DGamma.L2R69StemRootCuts
import DGamma.L2R69TerminalNativeObservation
import DGamma.L2R69WholeEightPrefixRootCuts
import DGamma.L2R69WholeRootCuts
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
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

||| Distinguish the prior reached history from the final Root8 insertion
||| at its physical cut. Either side certifies the original queried
||| prefix and edge, and the terminal case fixes the full action.
export
0 wholeRootTerminalSplit : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  {root : Nat} -> {component : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (wholeAttachmentTape returned life positive)) ->
  (Either (LT (locatedActionOrdinal birth) 24)
    (locatedActionOrdinal birth = 24, OInsert root Root component = OInsert 8 Root (publishingRoot True)),
   RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries) (beforeActionOccurrence birth) (locatedTransition birth))
wholeRootTerminalSplit returned life positive = partition
  (wholeEightPrefix returned life (releasedEpisode positive))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True)) OInsertTag
    (earlyApplicationChecked (rootEight positive)))
  (eightPhysicalSlot returned life positive) Refl
  (wholeEightPrefixRootCuts returned life (releasedEpisode positive)) (rootEightTerminalCuts returned life positive)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 partition : {pivot, final : St} -> (prior : Transitions (siblingState 0) pivot) -> (last : Transition pivot final) ->
      (0 width : transitionCount prior = 24) -> (0 read : transitionAction last = OInsert 8 Root (publishingRoot True)) ->
      (0 prefixFacts : NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) NoTransitions prior) ->
      (0 tailFacts : NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) prior
        (MoreTransitions last NoTransitions)) ->
      {root : Nat} -> {component : Component Bool (\_ => Unit) Unit String} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) (appendTransitions prior (MoreTransitions last NoTransitions))) ->
      (Either (LT (locatedActionOrdinal birth) 24)
        (locatedActionOrdinal birth = 24, OInsert root Root component = OInsert 8 Root (publishingRoot True)),
       RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries) (beforeActionOccurrence birth) (locatedTransition birth))
    partition prior last width read prefixFacts tailFacts birth =
      case dispatchRootCut (fst fixtureDictionaries) (snd fixtureDictionaries) prior (MoreTransitions last NoTransitions)
           prefixFacts tailFacts birth of
        (Left early, fact) => (Left (replace {p = LT (locatedActionOrdinal birth)} width early), fact)
        (Right (site ** _), fact) => case terminalNativeObservation prior last birth site of
          (atEnd, label) => (Right (trans atEnd width, trans label read), fact)
