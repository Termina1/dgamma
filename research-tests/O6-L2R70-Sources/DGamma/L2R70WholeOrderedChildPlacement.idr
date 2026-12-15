module DGamma.L2R70WholeOrderedChildPlacement

import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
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
import DGamma.L2R35NeutralLocation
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
import DGamma.L2R65RootEightCapital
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
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67WholeAfterBase
import DGamma.L2R67WholeOverSameBase
import DGamma.L2R68ArrivalControls
import DGamma.L2R68CheckedRemoveRetired
import DGamma.L2R68OldRemoveInput
import DGamma.L2R68OldRootSource
import DGamma.L2R68RetiredOldRoot
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R70BaseExternal
import DGamma.L2R70ExtensionExternal
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70OriginalExtendedTape
import DGamma.L2R70OriginalRowShape
import DGamma.L2R70PublicationExtension
import DGamma.L2R70PublishedFourRow
import DGamma.L2R70WholeChildThreeBirth
import DGamma.L2R70WholeChildThreeNoLifecycle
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

||| The frozen child clause for the certified original order: native
||| source-row classification selects Child3, and its real R66 birth is
||| fresh at slot 6. The conditional lifecycle order uses checked absence.
export
0 wholeOrderedChildPlacement : {state : SystemState Nat Bool (\_ => Unit) Unit String} -> (rows : OriginalEndpointRows state) ->
  (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  (n, parent : Nat) -> Elem n [0,3,5,6,8] ->
  (cell : Fiber Nat Bool (\_ => Unit) Unit String) ->
  lookupFiber @{fst fixtureDictionaries} n (registry state) = Just cell -> fiberParent cell = ChildOf parent ->
  (comp : Component Bool (\_ => Unit) Unit String **
   birth : LocatedGeneratedRegistration n parent comp (wholeAttachmentTape returned life positive) **
   (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} n (registry (registrationBefore birth)) = Nothing,
    (action : Action Nat Bool (\_ => Unit) Unit String) ->
    (step : LocatedActionOccurrence action (wholeAttachmentTape returned life positive)) ->
    isLifecycleAction action = True -> actionOwner action = n -> LT (registrationOrdinal birth) (locatedActionOrdinal step)))
wholeOrderedChildPlacement {state} rows returned life positive =
  discharge (wholeAttachmentTape returned life positive) (wholeChildThreeBirth returned life positive)
    (\step, active, own => wholeChildThreeNoLifecycle returned life positive step active own)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Claim : {end : St} -> Transitions (siblingState 0) end -> Nat -> Nat -> Type
    Claim run actor ancestor =
      (comp : Component Bool (\_ => Unit) Unit String ** birth : LocatedGeneratedRegistration actor ancestor comp run **
       (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
          @{fst fixtureDictionaries} actor (registry (registrationBefore birth)) = Nothing,
        (action : Action Nat Bool (\_ => Unit) Unit String) -> (step : LocatedActionOccurrence action run) ->
        isLifecycleAction action = True -> actionOwner action = actor -> LT (registrationOrdinal birth) (locatedActionOrdinal step)))

    0 install : {end : St} -> (run : Transitions (siblingState 0) end) -> (actor, ancestor : Nat) ->
      (0 indexes : (ancestor = 0, actor = 3)) -> Claim run 3 0 -> Claim run actor ancestor
    install run actor ancestor (p, n) cert =
      replace {p = \c => Claim run c ancestor} (sym n) (replace {p = Claim run 3} (sym p) cert)

    0 discharge : {end : St} -> (run : Transitions (siblingState 0) end) ->
      (0 born : (birth : LocatedGeneratedRegistration 3 0 (siblingProgram []) run **
        (registrationOrdinal birth = 6,
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
           @{fst fixtureDictionaries} 3 (registry (registrationBefore birth)) = Nothing))) ->
      (0 noOwn : {action : Action Nat Bool (\_ => Unit) Unit String} -> (step : LocatedActionOccurrence action run) ->
        isLifecycleAction action = True -> actionOwner action = 3 -> Void) ->
      (n, parent : Nat) -> Elem n [0,3,5,6,8] -> (cell : Fiber Nat Bool (\_ => Unit) Unit String) ->
      lookupFiber @{fst fixtureDictionaries} n (registry state) = Just cell -> fiberParent cell = ChildOf parent ->
      Claim run n parent
    discharge run (birth ** (_, fresh)) noOwn n parent _ cell found declared =
      case originalRowShape rows n cell found of
        (child, _, _) => install run n parent (child parent declared)
          (siblingProgram [] ** birth ** (fresh, \_, step, active, own => void (noOwn step active own)))
