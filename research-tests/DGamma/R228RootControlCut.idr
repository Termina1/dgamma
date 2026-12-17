module DGamma.R228RootControlCut

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19InsertionInsertionRowSpike
import DGamma.R227AttachedFirstSource
import DGamma.R227AttachedRootFrame
import DGamma.R228RootControlLicense
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the root license from its original aligned native edge. Transfer it
||| directly across one original successful control, opposing no target oracle.
public export
0 rootAtControlCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {middle, finish : SystemState name key value world error} ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step rest) ->
  transitionAction step = OInsert root Root component ->
  (targetWorld : world) -> (target : Registry name key value world error) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORemove removed) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState targetWorld target) ->
  CheckedEarlyApplication name key world error value nameEq keyEq
    (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag
rootAtControlCut {name} {key} {world} {error} {value} nameEq keyEq root removed component
  ambient source step rest aligned labelled targetWorld target removedChecked =
  case sourceRootPlan nameEq keyEq root component ambient source step rest aligned labelled of
    (absent, disjoint, originalTag) =>
      case removeRootCut nameEq keyEq (componentProvisions component) root removed ambient source
        (MkSystemState targetWorld target) removedChecked absent disjoint of
        (fresh, guarded, reached) =>
          o19InsertFromAbsentGuards nameEq keyEq root Root component targetWorld target fresh guarded reached

||| The first attached birth at the cut reached by the original core and a
||| real coinitial foreign removal. The birth owns that exact native prefix.
export
0 attachedAtControlCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {actor : name} ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {first, middle, finish : SystemState name key value world error} ->
  (core : Transitions first (MkSystemState ambient source)) ->
  (step : Transition (MkSystemState ambient source) middle) -> (rest : Transitions middle finish) ->
  OrderedForcedRootBundle nameEq actor core [] (MoreTransitions step rest) ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core (MoreTransitions step rest)) ->
  (removed : name) -> Not (removed = actor) ->
  (targetWorld : world) -> (target : Registry name key value world error) ->
  (removedChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORemove removed) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState targetWorld target)) ->
  (root : name ** component : Component key value world error **
    native : CheckedEarlyApplication name key world error value nameEq keyEq
      (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag **
    (birth : LocatedActionOccurrence (OInsert root Root component)
      (appendTransitions
        (appendTransitions core (MoreTransitions (Fired nameEq keyEq (ORemove removed) ORemoveTag removedChecked) NoTransitions))
        (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions)) **
      (AttachedRelease name key world error value nameEq actor core component,
       locatedActionOrdinal birth = transitionCount
        (appendTransitions core (MoreTransitions (Fired nameEq keyEq (ORemove removed) ORemoveTag removedChecked) NoTransitions)),
       SameExternalOrchestration nameEq (MoreTransitions step NoTransitions)
        (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions))))
attachedAtControlCut {name} {key} {world} {error} {value} {actor} nameEq keyEq ambient source core step rest
  (ForcedBundleInsert root component _ _ labelled reason _) aligned removed foreignOwner targetWorld target removedChecked =
  consume (rootAtControlCut nameEq keyEq root removed component ambient source step rest
    (snd (alignedAppendSplit core (MoreTransitions step rest) aligned)) labelled targetWorld target removedChecked)
  where
    0 consume : (native : CheckedEarlyApplication name key world error value nameEq keyEq
      (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag) ->
      (root : name ** component : Component key value world error **
        native : CheckedEarlyApplication name key world error value nameEq keyEq
          (MkSystemState targetWorld target) (OInsert root Root component) OInsertTag **
        (birth : LocatedActionOccurrence (OInsert root Root component)
          (appendTransitions
            (appendTransitions core (MoreTransitions (Fired nameEq keyEq (ORemove removed) ORemoveTag removedChecked) NoTransitions))
            (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions)) **
          (AttachedRelease name key world error value nameEq actor core component,
           locatedActionOrdinal birth = transitionCount
            (appendTransitions core (MoreTransitions (Fired nameEq keyEq (ORemove removed) ORemoveTag removedChecked) NoTransitions)),
           SameExternalOrchestration nameEq (MoreTransitions step NoTransitions)
            (MoreTransitions (framedRootNativeEdge nameEq keyEq root component native) NoTransitions))))
    consume native = (root ** component ** native **
      MkLocatedActionOccurrence (MkSystemState targetWorld target) (earlyApplicationFinal native)
        (appendTransitions core (MoreTransitions (Fired nameEq keyEq (ORemove removed) ORemoveTag removedChecked) NoTransitions))
        (framedRootNativeEdge nameEq keyEq root component native) NoTransitions Refl Refl **
      (firstReasonReleased reason, Refl, singletonFramedExternal nameEq keyEq root component step labelled native))
attachedAtControlCut nameEq keyEq ambient source core step rest (ForcedBundleRetire _ _ _ _ prior _ _ _ _) _ _ _ _ _ _ =
  void (uninhabited prior)
attachedAtControlCut nameEq keyEq ambient source core step rest (ForcedBundleRemove _ _ _ _ prior _ _ _ _) _ _ _ _ _ _ =
  void (uninhabited prior)
