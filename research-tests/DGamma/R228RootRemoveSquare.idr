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

||| What the producer returns: actual second native edges, literal external
||| equality on the two paths, and agreement on observable endpoint data.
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

||| Classify the actual child removals on both cuts; match the full original
||| root action, including its Component payload, without a name quotient.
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
