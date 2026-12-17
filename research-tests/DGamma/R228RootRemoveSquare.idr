module DGamma.R228RootRemoveSquare

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedFirstSource
import DGamma.R228RootControlCut
import DGamma.R228RootControlLicense
import DGamma.R228RootRemoveAlgebra
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual removed binding is a child, so this removal is an internal
||| edge on this very trace. Different owners alone would not ensure this.
public export
0 childRemoveNotRootInput :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (removed, parent : name) ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> transitionAction step = ORemove removed ->
  (child : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed (registry before) = Just child ->
  fiberParent child = ChildOf parent -> RootOrchestrationStep nameEq step -> Void
childRemoveNotRootInput nameEq removed parent step labelled child found attached (RootInsertStep other) =
  case trans (sym labelled) other of Refl impossible
childRemoveNotRootInput nameEq removed parent step labelled child found attached (RootRetireStep old other parentIsRoot action) =
  case trans (sym labelled) action of Refl impossible
childRemoveNotRootInput nameEq removed parent step labelled child found attached (RootRemoveStep old other parentIsRoot action) =
  case trans (sym labelled) action of
    Refl => case justInjective (trans (sym found) other) of
      Refl => case trans (sym attached) parentIsRoot of Refl impossible

||| Proposed carrier; this module does not construct it. It asks for actual
||| second native edges, literal external equality and observable endpoints.
||| The two remove slots are not indexed by a shared ORemove label.
public export
record RootRemoveSquare
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (root : name) (component : Component key value world error)
  {first, inserted, deleted : SystemState name key value world error}
  (rootFirst : Transition first inserted) (removeFirst : Transition first deleted) where
  constructor MkRootRemoveSquare
  insertRemoveEnd : SystemState name key value world error
  removeInsertEnd : SystemState name key value world error
  removeSecond : Transition inserted insertRemoveEnd
  rootSecond : Transition deleted removeInsertEnd
  0 squareInitialRootIs : transitionAction rootFirst = OInsert root Root component
  0 squareLaterRootIs : transitionAction rootSecond = OInsert root Root component
  0 squareExternal : SameExternalOrchestration nameEq
    (MoreTransitions rootFirst (MoreTransitions removeSecond NoTransitions))
    (MoreTransitions removeFirst (MoreTransitions rootSecond NoTransitions))
  0 squareAmbient : worldState insertRemoveEnd = worldState removeInsertEnd
  0 squareBindings : bindings (registry insertRemoveEnd) = bindings (registry removeInsertEnd)

||| Given both non-root proofs, skip the two internal edges and match the
||| full root action, including its Component payload, without a name quotient.
public export
0 rootRemovalExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root : name) -> (component : Component key value world error) ->
  {first, inserted, deleted, leftEnd, rightEnd : SystemState name key value world error} ->
  (rootFirst : Transition first inserted) -> (removeFirst : Transition first deleted) ->
  (removeLater : Transition inserted leftEnd) -> (rootLater : Transition deleted rightEnd) ->
  transitionAction rootFirst = OInsert root Root component ->
  transitionAction rootLater = OInsert root Root component ->
  (RootOrchestrationStep nameEq removeFirst -> Void) ->
  (RootOrchestrationStep nameEq removeLater -> Void) ->
  SameExternalOrchestration nameEq
    (MoreTransitions rootFirst (MoreTransitions removeLater NoTransitions))
    (MoreTransitions removeFirst (MoreTransitions rootLater NoTransitions))
rootRemovalExternal nameEq root component rootFirst removeFirst removeLater rootLater rootFirstIs rootLaterIs firstInternal laterInternal =
  SkipRightInternal removeFirst (MoreTransitions rootLater NoTransitions) firstInternal
    (MatchExternalInput (OInsert root Root component) rootFirst (MoreTransitions removeLater NoTransitions)
      (RootInsertStep rootFirstIs) rootLater NoTransitions (RootInsertStep rootLaterIs) rootFirstIs rootLaterIs
      (SkipLeftInternal removeLater NoTransitions laterInternal SameExternalOrchestrationEnd))

||| Positions and typed birth stamps of the actual two serial arms, relative
||| to their distinct two-edge paths, independent of final-state comparison.
public export
0 rootRemovalTypedBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (root : name) -> (component : Component key value world error) ->
  {first, inserted, deleted, leftEnd, rightEnd : SystemState name key value world error} ->
  (rootFirst : Transition first inserted) -> (removeFirst : Transition first deleted) ->
  (removeLater : Transition inserted leftEnd) -> (rootLater : Transition deleted rightEnd) ->
  transitionAction rootFirst = OInsert root Root component ->
  transitionAction rootLater = OInsert root Root component ->
  (left : LocatedActionOccurrence (OInsert root Root component)
    (MoreTransitions rootFirst (MoreTransitions removeLater NoTransitions)) **
    (right : LocatedActionOccurrence (OInsert root Root component)
      (MoreTransitions removeFirst (MoreTransitions rootLater NoTransitions)) **
      (locatedRegistrationGeneration left = MkRegistrationGeneration root 0,
       locatedRegistrationGeneration right = MkRegistrationGeneration root 1)))
rootRemovalTypedBirths {first} {inserted} {deleted} {rightEnd} root component rootFirst removeFirst removeLater rootLater firstIs laterIs =
  (MkLocatedActionOccurrence first inserted NoTransitions rootFirst (MoreTransitions removeLater NoTransitions) firstIs Refl **
   MkLocatedActionOccurrence deleted rightEnd (MoreTransitions removeFirst NoTransitions) rootLater NoTransitions laterIs Refl **
   (Refl, Refl))

||| Derive just the late child removal from two original checked coinitial
||| inputs. The parent test constrains the original row, not the new cut.
public export
0 squareFromNativeFork :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (inserted, deleted : SystemState name key value world error) ->
  (rootChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (OInsert root Root component) (MkSystemState ambient source) = Just (OInsertTag, inserted)) ->
  (removeChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORemove removed) (MkSystemState ambient source) = Just (ORemoveTag, deleted)) ->
  ((old : Fiber name key value world error) ->
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed source = Just old ->
    fiberParent old = ChildOf parent) ->
  (late : CheckedEarlyApplication name key world error value nameEq keyEq inserted (ORemove removed) ORemoveTag **
    (RootOrchestrationStep nameEq (Fired {before = inserted} {afterState = earlyApplicationFinal late}
       nameEq keyEq (ORemove removed) ORemoveTag (earlyApplicationChecked late)) -> Void))
squareFromNativeFork {name} {key} {world} {error} {value} nameEq keyEq root removed parent component ambient source
  inserted deleted rootChecked removeChecked originalChild =
  case foreignInsertPlanView nameEq keyEq root Root component ambient source OInsertTag inserted
    (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState ambient source) inserted OInsertTag rootChecked) of
    MkForeignInsertPlanView absent guard =>
      case removeSuccessView nameEq keyEq removed ambient source ORemoveTag deleted
        (checkedActionProjects nameEq keyEq (ORemove removed) (MkSystemState ambient source) deleted ORemoveTag removeChecked) of
        MkRemoveSuccessView old found removable leaf =>
          case removeGuardUnderFreshRoot nameEq root removed component source absent old found removable leaf of
            (lateFound, lateGuard) =>
              (MkCheckedEarlyApplication _
                (checkRawAtExactEndpoint nameEq keyEq (ORemove removed) ORemoveTag _ _
                  (checkedActionTargetValid nameEq keyEq (OInsert root Root component) (MkSystemState ambient source) _ OInsertTag rootChecked)
                  (removeRawAtFound nameEq keyEq removed ambient _ old lateFound lateGuard)) **
               childRemoveNotRootInput nameEq removed parent _ Refl old lateFound (originalChild old found))
