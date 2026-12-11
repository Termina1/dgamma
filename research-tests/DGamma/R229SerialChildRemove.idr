module DGamma.R229SerialChildRemove

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedFirstSource
import DGamma.R228RootControlCut
import DGamma.R228RootRemoveAlgebra
import DGamma.R228RootRemoveSquare
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A root adds no child for any owner; native child-presence can be read
||| equally on the exact insertion target or the old registry.
public export
0 serialRootChildScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber @{nameEq} root source = Nothing) ->
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed
    (insertBinding @{nameEq} root (freshFiber component Root) source absent) =
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed source
serialRootChildScan {name} {key} {world} {error} {value} nameEq root removed component source absent =
  cong (hasChildIn {name} {key} {value} {world} {error} @{nameEq} removed)
    (insertBindingRuntimeBindings nameEq root (freshFiber component Root) source absent)

||| The row about to be removed really has a parent. It therefore is not
||| the newly inserted root, even before an old lookup has been recovered.
public export
0 serialRemovedNotRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber @{nameEq} root source = Nothing) ->
  (old : Fiber name key value world error) ->
  lookupFiber @{nameEq} removed (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old ->
  fiberParent old = ChildOf parent -> Not (removed = root)
serialRemovedNotRoot {name} {key} {world} {error} {value} nameEq root removed parent component source absent old found attached same =
  case trans (sym attached) (cong fiberParent (justInjective
    (trans (sym (replace {p = \named => lookupFiber {name} {key} {value} {world} {error} @{nameEq} named
      (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old} same found))
      (lookupInserted @{nameEq} root (freshFiber component Root) source absent)))) of Refl impossible

||| Recover the same child and its entire removal guard at the earlier cut.
||| The late leaf observation is reflected, not assumed at the earlier cut.
public export
0 serialChildRemovalGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (source : Registry name key value world error) ->
  (absent : lookupFiber @{nameEq} root source = Nothing) ->
  (old : Fiber name key value world error) ->
  (lateFound : lookupFiber @{nameEq} removed (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just old) ->
  (attached : fiberParent old = ChildOf parent) ->
  (retired old && isInactive (fiberLifecycle old) &&
    not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed
      (insertBinding @{nameEq} root (freshFiber component Root) source absent))) = True ->
  hasChild {name} {key} {value} {world} {error} @{nameEq} removed
    (insertBinding @{nameEq} root (freshFiber component Root) source absent) = False ->
  (lookupFiber @{nameEq} removed source = Just old,
   (retired old && isInactive (fiberLifecycle old) &&
     not (hasChild {name} {key} {value} {world} {error} @{nameEq} removed source)) = True,
   hasChild {name} {key} {value} {world} {error} @{nameEq} removed source = False)
serialChildRemovalGuard {name} {key} {world} {error} {value} nameEq root removed parent component source absent old lateFound attached lateGuard lateLeaf =
  (trans (sym (lookupInsertOther @{nameEq} removed root
    (serialRemovedNotRoot nameEq root removed parent component source absent old lateFound attached)
    (freshFiber component Root) source absent)) lateFound,
   replace {p = \children => (retired old && isInactive (fiberLifecycle old) && not children) = True}
     (serialRootChildScan nameEq root removed component source absent) lateGuard,
   trans (sym (serialRootChildScan nameEq root removed component source absent)) lateLeaf)

||| Pull a real late child removal back over the already checked root
||| insertion. The earlier checked edge ends at the original registry;
||| it gives original WF without furnishing any removal premise there.
public export
0 serialRemovalAtCoinitialCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (prior : SystemState name key value world error) ->
  (priorAction : Action name key value world error) -> (priorTag : RuleTag) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} priorAction prior = Just (priorTag, MkSystemState ambient source) ->
  (inserted, end : SystemState name key value world error) -> (rootTag, removeTag : RuleTag) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (OInsert root Root component) (MkSystemState ambient source) = Just (rootTag, inserted) ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove removed) inserted = Just (removeTag, end) ->
  ((old : Fiber name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed (registry inserted) = Just old ->
    fiberParent old = ChildOf parent) ->
  (earlyChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove removed) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)) **
    (RootOrchestrationStep nameEq (Fired {before = MkSystemState ambient source}
      {afterState = MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)}
      nameEq keyEq (ORemove removed) ORemoveTag earlyChecked) -> Void))
serialRemovalAtCoinitialCut {name} {key} {world} {error} {value} nameEq keyEq root removed parent component ambient source
  prior priorAction priorTag earlier inserted end rootTag removeTag rootChecked lateChecked actualChild =
  case foreignInsertPlanView nameEq keyEq root Root component ambient source rootTag inserted
    (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState ambient source) inserted rootTag rootChecked) of
    MkForeignInsertPlanView absent insertGuard =>
      case removeSuccessView nameEq keyEq removed ambient
        (insertBinding @{nameEq} root (freshFiber component Root) source absent) removeTag end
        (checkedActionProjects nameEq keyEq (ORemove removed) _ end removeTag lateChecked) of
        MkRemoveSuccessView old lateFound lateGuard lateLeaf =>
          case serialChildRemovalGuard nameEq root removed parent component source absent old lateFound
            (actualChild old lateFound) lateGuard lateLeaf of
            (found, guard, leaf) =>
              certify old found (actualChild old lateFound)
                (checkRawAtExactEndpoint nameEq keyEq (ORemove removed) ORemoveTag _ _
                  (checkedActionTargetValid nameEq keyEq priorAction prior _ priorTag earlier)
                  (removeRawAtFound nameEq keyEq removed ambient source old found guard))
  where
    0 certify : (old : Fiber name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed source = Just old ->
      fiberParent old = ChildOf parent ->
      (checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove removed) (MkSystemState ambient source) =
        Just (ORemoveTag, MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source))) ->
      (earlyChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove removed) (MkSystemState ambient source) =
        Just (ORemoveTag, MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)) **
        (RootOrchestrationStep nameEq (Fired {before = MkSystemState ambient source}
      {afterState = MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)}
      nameEq keyEq (ORemove removed) ORemoveTag earlyChecked) -> Void))
    certify old found attached checked =
      (checked ** childRemoveNotRootInput nameEq removed parent _ Refl old found attached)

||| Use the original three-edge spine, not two evaluator successes at the
||| original cut. Its first edge gives the WF of the middle, pre-root cut.
public export
0 serialAlignedChildRemoval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {prior, inserted, end : SystemState name key value world error} ->
  (priorStep : Transition prior (MkSystemState ambient source)) ->
  (rootStep : Transition (MkSystemState ambient source) inserted) ->
  (removeStep : Transition inserted end) ->
  AlignedTransitions name key world error value nameEq keyEq
    (MoreTransitions priorStep (MoreTransitions rootStep (MoreTransitions removeStep NoTransitions))) ->
  transitionAction rootStep = OInsert root Root component -> transitionAction removeStep = ORemove removed ->
  ((old : Fiber name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed (registry inserted) = Just old ->
    fiberParent old = ChildOf parent) ->
  (earlyChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORemove removed) (MkSystemState ambient source) =
      Just (ORemoveTag, MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)) **
    (RootOrchestrationStep nameEq (Fired {before = MkSystemState ambient source}
      {afterState = MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)}
      nameEq keyEq (ORemove removed) ORemoveTag earlyChecked) -> Void))
serialAlignedChildRemoval nameEq keyEq root removed parent component ambient source {prior} {inserted} {end} _ _ _
  (AlignedStep previous previousTag earlier _ (AlignedStep birth birthTag born _ (AlignedStep removal removalTag removedLater _ AlignedEnd)))
  birthIs removeIs actualChild =
    case birthIs of
      Refl => case removeIs of
        Refl => serialRemovalAtCoinitialCut nameEq keyEq root removed parent component ambient source
          prior previous previousTag earlier inserted end birthTag removalTag born removedLater actualChild

||| Replay the same full root action after the independently computed early
||| removal. Both pieces come from the original serial native spine.
public export
0 serialRootAfterDerivedRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {prior, inserted, end : SystemState name key value world error} ->
  (priorStep : Transition prior (MkSystemState ambient source)) ->
  (rootStep : Transition (MkSystemState ambient source) inserted) ->
  (removeStep : Transition inserted end) ->
  AlignedTransitions name key world error value nameEq keyEq
    (MoreTransitions priorStep (MoreTransitions rootStep (MoreTransitions removeStep NoTransitions))) ->
  transitionAction rootStep = OInsert root Root component -> transitionAction removeStep = ORemove removed ->
  ((old : Fiber name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed (registry inserted) = Just old ->
    fiberParent old = ChildOf parent) ->
  (earlyChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORemove removed) (MkSystemState ambient source) =
      Just (ORemoveTag, MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)) **
    (RootOrchestrationStep nameEq (Fired {before = MkSystemState ambient source}
      {afterState = MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)}
      nameEq keyEq (ORemove removed) ORemoveTag earlyChecked) -> Void,
     CheckedEarlyApplication name key world error value nameEq keyEq
       (MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source))
       (OInsert root Root component) OInsertTag))
serialRootAfterDerivedRemove nameEq keyEq root removed parent component ambient source priorStep rootStep removeStep aligned born removedLater actualChild =
  case serialAlignedChildRemoval nameEq keyEq root removed parent component ambient source priorStep rootStep removeStep aligned born removedLater actualChild of
    (checked ** internal) =>
      (checked ** (internal, rootAtControlCut nameEq keyEq root removed component ambient source
        rootStep (MoreTransitions removeStep NoTransitions)
        (snd (alignedAppendSplit (MoreTransitions priorStep NoTransitions) (MoreTransitions rootStep (MoreTransitions removeStep NoTransitions)) aligned))
        born ambient (deleteBinding @{nameEq} removed source) checked))

||| The actual reordered segment keeps its one literal external input. The
||| two internal classifications refer to the original and produced edges.
public export
0 serialExternalAfterMove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, removed, parent : name) ->
  (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {prior, inserted, end : SystemState name key value world error} ->
  (priorStep : Transition prior (MkSystemState ambient source)) ->
  (rootStep : Transition (MkSystemState ambient source) inserted) ->
  (removeStep : Transition inserted end) ->
  AlignedTransitions name key world error value nameEq keyEq
    (MoreTransitions priorStep (MoreTransitions rootStep (MoreTransitions removeStep NoTransitions))) ->
  transitionAction rootStep = OInsert root Root component -> transitionAction removeStep = ORemove removed ->
  ((old : Fiber name key value world error) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} removed (registry inserted) = Just old ->
    fiberParent old = ChildOf parent) ->
  (newEnd : SystemState name key value world error **
    early : Transition (MkSystemState ambient source)
      (MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)) **
    later : Transition (MkSystemState ambient (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source)) newEnd **
    (transitionAction early = ORemove removed,
     transitionAction later = OInsert root Root component,
     SameExternalOrchestration nameEq
       (MoreTransitions rootStep (MoreTransitions removeStep NoTransitions))
       (MoreTransitions early (MoreTransitions later NoTransitions))))
serialExternalAfterMove {name} {key} {world} {error} {value} nameEq keyEq root removed parent component ambient source
  {inserted} {end} priorStep rootStep removeStep aligned born removedLater actualChild =
  case serialRootAfterDerivedRemove nameEq keyEq root removed parent component ambient source priorStep rootStep removeStep aligned born removedLater actualChild of
    (checked ** (internal, native)) =>
      (earlyApplicationFinal native **
       Fired nameEq keyEq (ORemove removed) ORemoveTag checked **
       Fired nameEq keyEq (OInsert root Root component) OInsertTag (earlyApplicationChecked native) **
       (Refl, Refl, rootRemovalExternal nameEq root component rootStep _ removeStep _ born Refl internal lateInternal))
  where
    0 lateInternal : RootOrchestrationStep nameEq removeStep -> Void
    lateInternal (RootInsertStep other) = case trans (sym removedLater) other of Refl impossible
    lateInternal (RootRetireStep old found parentRoot other) = case trans (sym removedLater) other of Refl impossible
    lateInternal (RootRemoveStep old found parentRoot other) = case trans (sym removedLater) other of
      Refl => case trans (sym (actualChild old found)) parentRoot of Refl impossible
