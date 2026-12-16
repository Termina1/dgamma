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

private
0 rootAcrossLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {source, afterSource, target, afterTarget : SystemState name key value world error} ->
  (nameEq : DecEq name) ->
  (old : Transition source afterSource) -> (new : Transition target afterTarget) ->
  transitionAction new = transitionAction old ->
  lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
    (actionOwner (transitionAction old)) (registry target) =
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
      (actionOwner (transitionAction old)) (registry source) ->
  RootOrchestrationStep nameEq old -> RootOrchestrationStep nameEq new
rootAcrossLookup nameEq old new action same (RootInsertStep previous) = RootInsertStep (trans action previous)
rootAcrossLookup {key} {value} {world} {error} {source} {target} nameEq old new action same (RootRetireStep fiber found parent previous) =
  RootRetireStep fiber (trans (replace {p = \actor =>
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} actor (registry target) =
      lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} actor (registry source)}
      (cong actionOwner previous) same) found) parent (trans action previous)
rootAcrossLookup {key} {value} {world} {error} {source} {target} nameEq old new action same (RootRemoveStep fiber found parent previous) =
  RootRemoveStep fiber (trans (replace {p = \actor =>
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} actor (registry target) =
      lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} actor (registry source)}
      (cong actionOwner previous) same) found) parent (trans action previous)

private
0 foreignOccurrenceLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (queried : name) ->
  {before, afterState : SystemState name key value world error} -> (step : Transition before afterState) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step NoTransitions) ->
  Not (queried = actionOwner (transitionAction step)) ->
  lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} queried (registry afterState) =
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} queried (registry before)
foreignOccurrenceLookup nameEq keyEq queried {before} {afterState} _ (AlignedStep action tag checked _ AlignedEnd) distinct =
  systemLocalUpdateForeign nameEq queried (actionOwner action) distinct before afterState
    (applyActionLocalUpdate nameEq keyEq action before afterState tag
      (checkedActionProjects nameEq keyEq action before afterState tag checked))

private
0 rootBackAcrossLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {source, afterSource, target, afterTarget : SystemState name key value world error} ->
  (nameEq : DecEq name) ->
  (old : Transition source afterSource) -> (new : Transition target afterTarget) ->
  transitionAction new = transitionAction old ->
  lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
    (actionOwner (transitionAction old)) (registry target) =
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
      (actionOwner (transitionAction old)) (registry source) ->
  RootOrchestrationStep nameEq new -> RootOrchestrationStep nameEq old
rootBackAcrossLookup {key} {value} {world} {error} {source} {target} nameEq old new action same =
  rootAcrossLookup nameEq new old (sym action) (replace {p = \actor =>
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} actor (registry source) =
      lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error} actor (registry target)}
      (sym (cong actionOwner action)) (sym same))

||| The actual pair may contain an external input, but not two. Keeping this
||| indexed by source transitions prevents classification by raw names alone.
public export
data OccurrenceInputOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {first, middle, last : SystemState name key value world error} ->
  Transition first middle -> Transition middle last -> Type where
  LeftInput :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    RootOrchestrationStep nameEq left -> Not (RootOrchestrationStep nameEq right) ->
    OccurrenceInputOrder nameEq left right
  RightInput :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    Not (RootOrchestrationStep nameEq left) -> RootOrchestrationStep nameEq right ->
    OccurrenceInputOrder nameEq left right
  BothInternal :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {first, middle, last : SystemState name key value world error} ->
    {left : Transition first middle} -> {right : Transition middle last} ->
    Not (RootOrchestrationStep nameEq left) -> Not (RootOrchestrationStep nameEq right) ->
    OccurrenceInputOrder nameEq left right

export
0 inspectOccurrenceInputOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  Either (RootOrchestrationStep nameEq left, RootOrchestrationStep nameEq right) (OccurrenceInputOrder nameEq left right)
inspectOccurrenceInputOrder nameEq left right =
  case (decideOccurrenceRoot nameEq left, decideOccurrenceRoot nameEq right) of
    (Yes rootL, Yes rootR) => Left (rootL, rootR)
    (Yes rootL, No internal) => Right (LeftInput rootL internal)
    (No internal, Yes rootR) => Right (RightInput internal rootR)
    (No rootL, No rootR) => Right (BothInternal rootL rootR)

||| Preserve the external projection of a distinct-owner diamond, provided
||| it does not exchange two external inputs. Parent status is transported
||| through actual foreign local updates, not inferred from the rule label.
export
0 preserveOccurrenceExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  Not (actionOwner (transitionAction left) = actionOwner (transitionAction right)) ->
  OccurrenceInputOrder nameEq left right ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  SameExternalOrchestration nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
    (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
preserveOccurrenceExternal {key} {value} {world} {error} {first} {middle} nameEq keyEq left right aligned distinct input diamond =
  preserve input
  where
    0 leftFrame : lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
      (actionOwner (transitionAction left)) (registry (swappedMiddle diamond)) =
      lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
        (actionOwner (transitionAction left)) (registry first)
    leftFrame = foreignOccurrenceLookup nameEq keyEq (actionOwner (transitionAction left)) (movedRight diamond)
      (fst (alignedAppendSplit (MoreTransitions (movedRight diamond) NoTransitions)
        (MoreTransitions (movedLeft diamond) NoTransitions) (movedPairAligned diamond)))
      (\same => distinct (trans same (cong actionOwner (movedRightAction diamond))))

    0 rightFrame : lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
      (actionOwner (transitionAction right)) (registry first) =
      lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
        (actionOwner (transitionAction right)) (registry middle)
    rightFrame = sym (foreignOccurrenceLookup nameEq keyEq (actionOwner (transitionAction right)) left
      (fst (alignedAppendSplit (MoreTransitions left NoTransitions) (MoreTransitions right NoTransitions) aligned))
      (\same => distinct (sym same)))

    0 preserve : OccurrenceInputOrder nameEq left right ->
      SameExternalOrchestration nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
        (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
    preserve (LeftInput root internal) =
      SkipRightInternal (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)
        (internal . rootBackAcrossLookup nameEq right (movedRight diamond) (movedRightAction diamond) rightFrame)
        (MatchExternalInput (transitionAction left) left (MoreTransitions right NoTransitions) root (movedLeft diamond)
          NoTransitions (rootAcrossLookup nameEq left (movedLeft diamond) (movedLeftAction diamond) leftFrame root)
          Refl (movedLeftAction diamond) (SkipLeftInternal right NoTransitions internal SameExternalOrchestrationEnd))
    preserve (RightInput internal root) =
      SkipLeftInternal left (MoreTransitions right NoTransitions) internal
        (MatchExternalInput (transitionAction right) right NoTransitions root (movedRight diamond)
          (MoreTransitions (movedLeft diamond) NoTransitions)
          (rootAcrossLookup nameEq right (movedRight diamond) (movedRightAction diamond) rightFrame root)
          Refl (movedRightAction diamond) (SkipRightInternal (movedLeft diamond) NoTransitions
            (internal . rootBackAcrossLookup nameEq left (movedLeft diamond) (movedLeftAction diamond) leftFrame)
            SameExternalOrchestrationEnd))
    preserve (BothInternal noLeft noRight) =
      SkipLeftInternal left (MoreTransitions right NoTransitions) noLeft (SkipLeftInternal right NoTransitions noRight
        (SkipRightInternal (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)
          (noRight . rootBackAcrossLookup nameEq right (movedRight diamond) (movedRightAction diamond) rightFrame)
          (SkipRightInternal (movedLeft diamond) NoTransitions
            (noLeft . rootBackAcrossLookup nameEq left (movedLeft diamond) (movedLeftAction diamond) leftFrame)
            SameExternalOrchestrationEnd)))
