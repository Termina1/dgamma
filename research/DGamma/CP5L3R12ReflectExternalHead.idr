module DGamma.CP5L3R12ReflectExternalHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12RootControlFlag
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Reflection is edge-local. Reading a True root flag constructs a native
||| root step; every genuine root step forces that flag on its exact source.
public export
0 l3r12ReflectExternalHead : (nameEq : DecEq Nat) ->
  {before, afterState : SystemState Nat Void (const Unit) Unit Void} -> (step : Transition before afterState) ->
  ( ((0 positive : l3r12ExternalHeadFlag nameEq before (transitionAction step) = True) -> RootOrchestrationStep nameEq step),
    RootOrchestrationStep nameEq step -> l3r12ExternalHeadFlag nameEq before (transitionAction step) = True)
l3r12ReflectExternalHead nameEq {before} step = (forAction (transitionAction step) Refl, readRoot)
  where
    0 readRoot : RootOrchestrationStep nameEq step -> l3r12ExternalHeadFlag nameEq before (transitionAction step) = True
    readRoot (RootInsertStep exact) = rewrite exact in Refl
    readRoot (RootRetireStep fiber found rooted exact) = rewrite exact in rewrite found in rewrite rooted in Refl
    readRoot (RootRemoveStep fiber found rooted exact) = rewrite exact in rewrite found in rewrite rooted in Refl

    0 consumeControl : (actor : Nat) ->
      (0 confirm : (fiber : Fiber Nat Void (const Unit) Unit Void) ->
        lookupFiber @{nameEq} actor (registry before) = Just fiber -> fiberParent fiber = Root -> RootOrchestrationStep nameEq step) ->
      (seen : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 exact : lookupFiber @{nameEq} actor (registry before) = seen) ->
      (0 positive : l3r12RootControlFlag (map fiberParent seen) = True) -> RootOrchestrationStep nameEq step
    consumeControl actor confirm Nothing found Refl impossible
    consumeControl actor confirm (Just fiber) found positive = byParent (fiberParent fiber) Refl positive
      where
        0 byParent : (observed : Parent Nat) -> (0 readback : fiberParent fiber = observed) ->
          (0 yes : l3r12RootControlFlag (Just observed) = True) -> RootOrchestrationStep nameEq step
        byParent Root rooted yes = confirm fiber found rooted
        byParent (ChildOf owner) exact Refl impossible

    0 forAction : (action : Action Nat Void (const Unit) Unit Void) -> (0 exact : transitionAction step = action) ->
      (0 positive : l3r12ExternalHeadFlag nameEq before action = True) -> RootOrchestrationStep nameEq step
    forAction (OInsert actor Root component) exact positive = RootInsertStep exact
    forAction (OInsert actor (ChildOf owner) component) exact Refl impossible
    forAction (ORetire actor) exact positive = consumeControl actor
      (\fiber, found, rooted => RootRetireStep {n = actor} {transition = step} fiber found rooted exact)
      (lookupFiber @{nameEq} actor (registry before)) Refl positive
    forAction (ORemove actor) exact positive = consumeControl actor
      (\fiber, found, rooted => RootRemoveStep {n = actor} {transition = step} fiber found rooted exact)
      (lookupFiber @{nameEq} actor (registry before)) Refl positive
    forAction (LBegin _) _ Refl impossible
    forAction (LAdvance _) _ Refl impossible
    forAction (LDivert _) _ Refl impossible
    forAction (LLeave _) _ Refl impossible
    forAction (LUnload _) _ Refl impossible
