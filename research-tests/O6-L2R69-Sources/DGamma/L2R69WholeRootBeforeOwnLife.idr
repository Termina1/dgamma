module DGamma.L2R69WholeRootBeforeOwnLife

import DGamma.CP3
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
import DGamma.L2R69OwnLifecycleFromRoles
import DGamma.L2R69OwnerActionRole
import DGamma.L2R69OwnerRolesAppend
import DGamma.L2R69ReleaseRouteRoles
import DGamma.L2R69ReturnedBaseOwnerRoles
import DGamma.L2R69ReturnedRouteOwnerRoles
import DGamma.L2R69RoleOrderOK
import DGamma.L2R69RoleOrderSound
import DGamma.L2R69RoleRootNames
import DGamma.L2R69RootlessCuts
import DGamma.L2R69StemOwnerRoles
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

||| Frozen CP3's universal root-own-lifecycle clause on the exact R66
||| tape. The implication ranges over two independently located actions;
||| neither an order list nor a chosen pair of fixture slots is assumed.
export
0 wholeRootBeforeOwnLife : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  {root : Nat} -> {component : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (wholeAttachmentTape returned life positive)) ->
  {action : Action Nat Bool (\_ => Unit) Unit String} ->
  (step : LocatedActionOccurrence action (wholeAttachmentTape returned life positive)) ->
  (0 active : isLifecycleAction action = True) -> (0 own : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal step)
wholeRootBeforeOwnLife returned life positive =
  discharge (wholeAttachmentTape returned life positive) (wholeOwnerRoles returned life positive)
  where
    Roles : List (Maybe (Either Nat Nat))
    Roles = [Just (Left 0), Just (Right 0), Nothing, Just (Right 0), Nothing, Just (Right 0), Nothing, Just (Right 0),
      Nothing, Nothing, Nothing, Nothing, Just (Left 4), Just (Left 5), Just (Right 5), Just (Right 5),
      Nothing, Nothing, Just (Left 6), Just (Right 6), Nothing, Just (Right 6), Nothing, Nothing, Just (Left 8)]

    0 discharge : {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
      (run : Transitions (siblingState 0) end) -> (0 read : map ownerActionRole (chainWord run) = Roles) ->
      {root : Nat} -> {component : Component Bool (\_ => Unit) Unit String} ->
      (birth : LocatedActionOccurrence (OInsert root Root component) run) ->
      {action : Action Nat Bool (\_ => Unit) Unit String} -> (step : LocatedActionOccurrence action run) ->
      (0 active : isLifecycleAction action = True) -> (0 own : actionOwner action = root) ->
      LT (locatedActionOrdinal birth) (locatedActionOrdinal step)
    discharge run read = ownLifecycleFromRoles (fst fixtureDictionaries) run
      (trans (cong (roleOrderOK (fst fixtureDictionaries)) read) Refl)
