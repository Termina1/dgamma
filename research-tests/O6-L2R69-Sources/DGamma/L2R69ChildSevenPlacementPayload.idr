module DGamma.L2R69ChildSevenPlacementPayload

import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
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
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32LocatedWord
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RemovalCatalog
import DGamma.L2R32RouteBirths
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
import DGamma.L2R66RootBirthNames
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
import DGamma.L2R67SingletonRemoval
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R69AfterBaseOwnerRoles
import DGamma.L2R69LifecycleOwnerRole
import DGamma.L2R69LocatedOwnerRole
import DGamma.L2R69OwnerActionRole
import DGamma.L2R69OwnerRolesAppend
import DGamma.L2R69ReleaseRouteRoles
import DGamma.L2R69ReturnedBaseOwnerRoles
import DGamma.L2R69ReturnedRouteOwnerRoles
import DGamma.L2R69RootlessCuts
import DGamma.L2R69StemOwnerRoles
import DGamma.L2R69WholeChildSevenBirth
import DGamma.L2R69WholeChildSevenFresh
import DGamma.L2R69WholeChildSevenNoLifecycle
import DGamma.L2R69WholeOwnerRoles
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

||| Fixed Child7/owner6 payload of CP3's child clause. This is separate
||| from proving that a comparison support state and its order select
||| this child (it is removed in the reached trace).
export
0 childSevenPlacementPayload : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (comp : Component Bool (\_ => Unit) Unit String **
    born : LocatedGeneratedRegistration 7 6 comp (wholeAttachmentTape returned life positive) **
    (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 7 (registry (registrationBefore born)) = Nothing,
     (action : Action Nat Bool (\_ => Unit) Unit String) ->
     (step : LocatedActionOccurrence action (wholeAttachmentTape returned life positive)) ->
     (0 active : isLifecycleAction action = True) -> (0 own : actionOwner action = 7) ->
     LT (registrationOrdinal born) (locatedActionOrdinal step)))
childSevenPlacementPayload returned life positive =
  (anchorComponent True ** wholeChildSevenBirth returned life positive **
    (wholeChildSevenFresh returned life positive,
     \_, step, active, own => void (wholeChildSevenNoLifecycle returned life positive step active own)))
