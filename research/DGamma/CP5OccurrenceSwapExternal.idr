module DGamma.CP5OccurrenceSwapExternal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 observeRetirement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (actor : name) -> (step : Transition before afterState) ->
  transitionAction step = ORetire actor ->
  (seen : Maybe (Fiber name key value world error)) ->
  lookupFiber @{nameEq} actor (registry before) = seen ->
  Dec (RootOrchestrationStep nameEq step)
observeRetirement nameEq actor step action Nothing absent = No missing
  where
    0 missing : Not (RootOrchestrationStep nameEq step)
    missing (RootRetireStep fiber present _ same) = case trans (sym action) same of
      Refl => absurd (trans (sym absent) present)
    missing (RootInsertStep same) = case trans (sym action) same of Refl impossible
    missing (RootRemoveStep _ _ _ same) = case trans (sym action) same of Refl impossible
observeRetirement nameEq actor step action (Just fiber) present with (fiberParent fiber) proof parent
  observeRetirement nameEq actor step action (Just fiber) present | Root = Yes (RootRetireStep fiber present parent action)
  observeRetirement nameEq actor step action (Just fiber) present | ChildOf owner = No child
    where
      0 child : Not (RootOrchestrationStep nameEq step)
      child (RootRetireStep actual found root same) = case trans (sym action) same of
        Refl => case trans (sym present) found of Refl => case trans (sym parent) root of Refl impossible
      child (RootInsertStep same) = case trans (sym action) same of Refl impossible
      child (RootRemoveStep _ _ _ same) = case trans (sym action) same of Refl impossible

private
0 observeRemoval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (actor : name) -> (step : Transition before afterState) ->
  transitionAction step = ORemove actor ->
  (seen : Maybe (Fiber name key value world error)) ->
  lookupFiber @{nameEq} actor (registry before) = seen ->
  Dec (RootOrchestrationStep nameEq step)
observeRemoval nameEq actor step action Nothing absent = No missing
  where
    0 missing : Not (RootOrchestrationStep nameEq step)
    missing (RootRemoveStep fiber present _ same) = case trans (sym action) same of
      Refl => absurd (trans (sym absent) present)
    missing (RootInsertStep same) = case trans (sym action) same of Refl impossible
    missing (RootRetireStep _ _ _ same) = case trans (sym action) same of Refl impossible
observeRemoval nameEq actor step action (Just fiber) present with (fiberParent fiber) proof parent
  observeRemoval nameEq actor step action (Just fiber) present | Root = Yes (RootRemoveStep fiber present parent action)
  observeRemoval nameEq actor step action (Just fiber) present | ChildOf owner = No child
    where
      0 child : Not (RootOrchestrationStep nameEq step)
      child (RootRemoveStep actual found root same) = case trans (sym action) same of
        Refl => case trans (sym present) found of Refl => case trans (sym parent) root of Refl impossible
      child (RootInsertStep same) = case trans (sym action) same of Refl impossible
      child (RootRetireStep _ _ _ same) = case trans (sym action) same of Refl impossible

private
0 notChildInsert :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (nameEq : DecEq name) -> (step : Transition before afterState) ->
  transitionAction step = OInsert actor (ChildOf parent) component ->
  Not (RootOrchestrationStep nameEq step)
notChildInsert nameEq step action (RootInsertStep same) = case trans (sym action) same of Refl impossible
notChildInsert nameEq step action (RootRetireStep _ _ _ same) = case trans (sym action) same of Refl impossible
notChildInsert nameEq step action (RootRemoveStep _ _ _ same) = case trans (sym action) same of Refl impossible

||| Decide the external projection at the actual source, including the live
||| parent of a retire/remove. A raw retire/remove label does not decide it.
export
0 decideOccurrenceRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (step : Transition before afterState) -> Dec (RootOrchestrationStep nameEq step)
decideOccurrenceRoot nameEq step@(Fired _ _ (OInsert actor Root component) _ _) = Yes (RootInsertStep Refl)
decideOccurrenceRoot nameEq step@(Fired _ _ (OInsert actor (ChildOf parent) component) _ _) =
  No (notChildInsert nameEq step Refl)
decideOccurrenceRoot {before} nameEq step@(Fired _ _ (ORetire actor) _ _) =
  observeRetirement nameEq actor step Refl (lookupFiber @{nameEq} actor (registry before)) Refl
decideOccurrenceRoot {before} nameEq step@(Fired _ _ (ORemove actor) _ _) =
  observeRemoval nameEq actor step Refl (lookupFiber @{nameEq} actor (registry before)) Refl
decideOccurrenceRoot nameEq step@(Fired _ _ (LBegin _) _ _) = No (o19LifecycleInternal nameEq step Refl)
decideOccurrenceRoot nameEq step@(Fired _ _ (LAdvance _) _ _) = No (o19LifecycleInternal nameEq step Refl)
decideOccurrenceRoot nameEq step@(Fired _ _ (LDivert _) _ _) = No (o19LifecycleInternal nameEq step Refl)
decideOccurrenceRoot nameEq step@(Fired _ _ (LLeave _) _ _) = No (o19LifecycleInternal nameEq step Refl)
decideOccurrenceRoot nameEq step@(Fired _ _ (LUnload _) _ _) = No (o19LifecycleInternal nameEq step Refl)
