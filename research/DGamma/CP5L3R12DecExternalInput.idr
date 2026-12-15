module DGamma.CP5L3R12DecExternalInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| External-input recognition uses the checked edge's source registry.
||| A raw ORetire/ORemove alone does not determine root ownership.
public export
0 l3r12DecExternalInput : (nameEq : DecEq Nat) ->
  {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
  (step : Transition before afterState) -> Dec (RootOrchestrationStep nameEq step)
l3r12DecExternalInput nameEq {before} step = byAction (transitionAction step) Refl
  where
    0 nonLifecycle : RootOrchestrationStep nameEq step -> isLifecycleAction (transitionAction step) = False
    nonLifecycle (RootInsertStep exact) = trans (cong isLifecycleAction exact) Refl
    nonLifecycle (RootRetireStep fiber found parent exact) = trans (cong isLifecycleAction exact) Refl
    nonLifecycle (RootRemoveStep fiber found parent exact) = trans (cong isLifecycleAction exact) Refl

    0 lifecycleCannot : isLifecycleAction (transitionAction step) = True -> RootOrchestrationStep nameEq step -> Void
    lifecycleCannot actual root = case trans (sym actual) (nonLifecycle root) of Refl impossible

    0 childInsertCannot : {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
      transitionAction step = OInsert child (ChildOf parent) component -> RootOrchestrationStep nameEq step -> Void
    childInsertCannot exact (RootInsertStep root) = case trans (sym exact) root of Refl impossible
    childInsertCannot exact (RootRetireStep fiber found parent root) = case trans (sym exact) root of Refl impossible
    childInsertCannot exact (RootRemoveStep fiber found parent root) = case trans (sym exact) root of Refl impossible

    0 retirementFiber : (actor : Nat) -> transitionAction step = ORetire actor -> RootOrchestrationStep nameEq step ->
      (fiber : Fiber Nat Void (const Unit) Unit Void **
        (lookupFiber @{nameEq} actor (registry before) = Just fiber, fiberParent fiber = Root))
    retirementFiber actor exact (RootInsertStep root) = case trans (sym exact) root of Refl impossible
    retirementFiber actor exact (RootRetireStep fiber found parent root) =
      case cong actionOwner (trans (sym exact) root) of Refl => (fiber ** (found, parent))
    retirementFiber actor exact (RootRemoveStep fiber found parent root) = case trans (sym exact) root of Refl impossible

    0 removalFiber : (actor : Nat) -> transitionAction step = ORemove actor -> RootOrchestrationStep nameEq step ->
      (fiber : Fiber Nat Void (const Unit) Unit Void **
        (lookupFiber @{nameEq} actor (registry before) = Just fiber, fiberParent fiber = Root))
    removalFiber actor exact (RootInsertStep root) = case trans (sym exact) root of Refl impossible
    removalFiber actor exact (RootRetireStep fiber found parent root) = case trans (sym exact) root of Refl impossible
    removalFiber actor exact (RootRemoveStep fiber found parent root) =
      case cong actionOwner (trans (sym exact) root) of Refl => (fiber ** (found, parent))

    0 inspectControl : (actor : Nat) ->
      (0 confirm : (fiber : Fiber Nat Void (const Unit) Unit Void) ->
        lookupFiber @{nameEq} actor (registry before) = Just fiber -> fiberParent fiber = Root -> RootOrchestrationStep nameEq step) ->
      (0 extract : RootOrchestrationStep nameEq step ->
        (fiber : Fiber Nat Void (const Unit) Unit Void **
          (lookupFiber @{nameEq} actor (registry before) = Just fiber, fiberParent fiber = Root))) ->
      (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 lookupExact : lookupFiber @{nameEq} actor (registry before) = observed) ->
      Dec (RootOrchestrationStep nameEq step)
    inspectControl actor confirm extract Nothing lookupExact = No (\root => case extract root of
      (fiber ** (found, parent)) => case trans (sym lookupExact) found of Refl impossible)
    inspectControl actor confirm extract (Just fiber) lookupExact =
      byParent (fiberParent fiber) Refl
      where
        0 byParent : (observed : Parent Nat) -> fiberParent fiber = observed -> Dec (RootOrchestrationStep nameEq step)
        byParent Root parentExact = Yes (confirm fiber lookupExact parentExact)
        byParent (ChildOf owner) parentExact = No (\root => case extract root of
          (actual ** (found, parent)) => case justInjective (trans (sym lookupExact) found) of
            Refl => case trans (sym parentExact) parent of Refl impossible)

    0 byAction : (action : Action Nat Void (const Unit) Unit Void) -> transitionAction step = action ->
      Dec (RootOrchestrationStep nameEq step)
    byAction (OInsert actor Root component) exact = Yes (RootInsertStep exact)
    byAction (OInsert actor (ChildOf owner) component) exact = No (childInsertCannot exact)
    byAction (ORetire actor) exact = inspectControl actor
      (\fiber, found, rooted => RootRetireStep {n = actor} {transition = step} fiber found rooted exact)
      (retirementFiber actor exact)
      (lookupFiber @{nameEq} actor (registry before)) Refl
    byAction (ORemove actor) exact = inspectControl actor
      (\fiber, found, rooted => RootRemoveStep {n = actor} {transition = step} fiber found rooted exact)
      (removalFiber actor exact)
      (lookupFiber @{nameEq} actor (registry before)) Refl
    byAction (LBegin actor) exact = No (lifecycleCannot (trans (cong isLifecycleAction exact) Refl))
    byAction (LAdvance actor) exact = No (lifecycleCannot (trans (cong isLifecycleAction exact) Refl))
    byAction (LDivert actor) exact = No (lifecycleCannot (trans (cong isLifecycleAction exact) Refl))
    byAction (LLeave actor) exact = No (lifecycleCannot (trans (cong isLifecycleAction exact) Refl))
    byAction (LUnload actor) exact = No (lifecycleCannot (trans (cong isLifecycleAction exact) Refl))
