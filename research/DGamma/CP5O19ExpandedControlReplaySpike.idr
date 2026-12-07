module DGamma.CP5O19ExpandedControlReplaySpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5O19SourceShapeSpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the two native controls of a registered name, not a lifecycle or
||| insertion tag. Source equations and lookups will refer to this same name.
public export
data O19LocalControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type where
  LocalRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
    {controlled : name} -> O19LocalControl {name} {key} {world} {error} {value}
      controlled (ORetire controlled)
  LocalRemove : {name, key, world, error : Type} -> {value : key -> Type} ->
    {controlled : name} -> O19LocalControl {name} {key} {world} {error} {value}
      controlled (ORemove controlled)

export
0 o19ControlOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {controlled : name} -> (step : Transition before afterState) ->
  {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction step = action -> PaperOrchestrationStep step
o19ControlOrchestration step LocalRetire exact = PaperRetireStep exact
o19ControlOrchestration step LocalRemove exact = PaperRemoveStep exact

export
0 o19ControlOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> actionOwner action = controlled
o19ControlOwner LocalRetire = Refl
o19ControlOwner LocalRemove = Refl

export
0 o19ControlRejectsInsertion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> (child : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> action = OInsert child parent component -> Void
o19ControlRejectsInsertion LocalRetire child parent component exact =
  case exact of Refl impossible
o19ControlRejectsInsertion LocalRemove child parent component exact =
  case exact of Refl impossible

||| A concrete child-source lookup rules out the corresponding external input.
export
0 o19ControlChildInternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {controlled, owner : name} ->
  {before, afterState : SystemState name key value world error} ->
  {action : Action name key value world error} -> (step : Transition before afterState) ->
  O19LocalControl controlled action -> transitionAction step = action ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} controlled (registry before) = Just fiber ->
  fiberParent fiber = ChildOf owner -> Not (RootOrchestrationStep nameEq step)
o19ControlChildInternal nameEq step LocalRetire action fiber found childParent (RootInsertStep rootAction) =
  case trans (sym action) rootAction of Refl impossible
o19ControlChildInternal nameEq step LocalRetire action fiber found childParent (RootRetireStep rootFiber rootFound rootParent rootAction) =
  case cong actionOwner (trans (sym action) rootAction) of
    Refl => case justInjective (trans (sym found) rootFound) of
      Refl => case trans (sym childParent) rootParent of Refl impossible
o19ControlChildInternal nameEq step LocalRetire action fiber found childParent (RootRemoveStep rootFiber rootFound rootParent rootAction) =
  case trans (sym action) rootAction of Refl impossible
o19ControlChildInternal nameEq step LocalRemove action fiber found childParent (RootInsertStep rootAction) =
  case trans (sym action) rootAction of Refl impossible
o19ControlChildInternal nameEq step LocalRemove action fiber found childParent (RootRetireStep rootFiber rootFound rootParent rootAction) =
  case trans (sym action) rootAction of Refl impossible
o19ControlChildInternal nameEq step LocalRemove action fiber found childParent (RootRemoveStep rootFiber rootFound rootParent rootAction) =
  case cong actionOwner (trans (sym action) rootAction) of
    Refl => case justInjective (trans (sym found) rootFound) of
      Refl => case trans (sym childParent) rootParent of Refl impossible

||| Native A/O guard producer. The frozen A/O proof moves Retire via exact
||| foreign lookup and Remove via that lookup and static-parent `hasChild`.
||| No CheckedEarlyApplication is an input to this orientation.
export
0 o19ActivationControlDiamond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  PaperActivationStep left ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction right = action ->
  Not (controlled = transitionActor left) ->
  LocalRelationalDiamond name key world error value nameEq keyEq left right
o19ActivationControlDiamond nameEq keyEq protocol source earlier left right later decomposition bundle activation control action foreignOwner =
  case o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle of
    (aligned, wellFormed, independent) =>
      activationOrchestrationDiamondSpike nameEq keyEq left right aligned activation
        (o19ControlOrchestration right control action)
        (\same => foreignOwner (trans (sym (trans (cong actionOwner action) (o19ControlOwner control)))
          (trans (sym (o19TransitionActorOwner right)) (sym same))))
        (\child, owner, component, inserted =>
          void (o19ControlRejectsInsertion control child (ChildOf owner) component (trans (sym action) inserted)))
        wellFormed independent

||| Use the SAME exact fiber from both real cuts. A child control is skipped;
||| an attached root control is matched once, in its existing external order.
export
0 o19MatchLocalControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {controlled : name} ->
  {leftBefore, leftAfter, leftFinal, rightBefore, rightAfter, rightFinal : SystemState name key value world error} ->
  {action : Action name key value world error} -> O19LocalControl controlled action ->
  (left : Transition leftBefore leftAfter) -> (right : Transition rightBefore rightAfter) ->
  transitionAction left = action -> transitionAction right = action ->
  (fiber : Fiber name key value world error) -> (parent : Parent name) -> fiberParent fiber = parent ->
  lookupFiber @{nameEq} controlled (registry leftBefore) = Just fiber ->
  lookupFiber @{nameEq} controlled (registry rightBefore) = Just fiber ->
  (leftTail : Transitions leftAfter leftFinal) -> (rightTail : Transitions rightAfter rightFinal) ->
  SameExternalOrchestration nameEq leftTail rightTail ->
  SameExternalOrchestration nameEq (MoreTransitions left leftTail) (MoreTransitions right rightTail)
o19MatchLocalControl nameEq control left right leftAction rightAction fiber (ChildOf owner) parent leftFound rightFound leftTail rightTail tail =
  SkipLeftInternal left leftTail (o19ControlChildInternal nameEq left control leftAction fiber leftFound parent)
    (SkipRightInternal right rightTail (o19ControlChildInternal nameEq right control rightAction fiber rightFound parent) tail)
o19MatchLocalControl nameEq LocalRetire left right leftAction rightAction fiber Root parent leftFound rightFound leftTail rightTail tail =
  MatchExternalInput (ORetire _) left leftTail (RootRetireStep fiber leftFound parent leftAction)
    right rightTail (RootRetireStep fiber rightFound parent rightAction) leftAction rightAction tail
o19MatchLocalControl nameEq LocalRemove left right leftAction rightAction fiber Root parent leftFound rightFound leftTail rightTail tail =
  MatchExternalInput (ORemove _) left leftTail (RootRemoveStep fiber leftFound parent leftAction)
    right rightTail (RootRemoveStep fiber rightFound parent rightAction) leftAction rightAction tail

||| Seal the actual A/O pair and its suffix, carrying the SAME fiber into
||| the exact earlier source of the moved control. Root controls contribute
||| exactly one matched input; no claim about two external blocks is made.
export
0 o19ActivationControlReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  PaperActivationStep left ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction right = action ->
  Not (controlled = transitionActor left) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} controlled (registry middle) = Just fiber ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
    (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond,
     lookupFiber @{nameEq} controlled (registry first) = Just fiber))
o19ActivationControlReplay nameEq keyEq protocol source earlier left right later decomposition bundle activation control action distinct fiber found =
  finish (o19ActivationControlDiamond nameEq keyEq protocol source earlier left right later decomposition bundle activation control action distinct)
  where
    0 finish : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
      (diamondOut : LocalRelationalDiamond name key world error value nameEq keyEq left right **
        (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamondOut,
         lookupFiber @{nameEq} controlled (registry first) = Just fiber))
    finish diamond =
      case o19RightControlBeforeSwap nameEq keyEq controlled left right
        (fst (o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle))
        diamond fiber found (\same => distinct (trans same (sym (o19TransitionActorOwner left)))) of
        (earlyFound, movedAction, movedTag) =>
          (diamond ** (adjacentSwapSuffixSpike nameEq keyEq protocol source earlier left right later decomposition bundle diamond
            (SkipLeftInternal left (MoreTransitions right NoTransitions) (o19ActivationInternal nameEq left activation)
              (o19MatchLocalControl nameEq control right (movedRight diamond) action (trans movedAction action)
                fiber (fiberParent fiber) Refl found earlyFound NoTransitions (MoreTransitions (movedLeft diamond) NoTransitions)
                (SkipRightInternal (movedLeft diamond) NoTransitions
                  (o19ActivationInternal nameEq (movedLeft diamond) (movedLeftActivationBranch diamond activation))
                  SameExternalOrchestrationEnd))), earlyFound))

||| Produce a nonempty native node on the exact current cursor and retain
||| its own new uniqueness proof. Nothing is re-run at a separate endpoint.
export
0 o19AdvanceActivationControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, first, middle, last : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} ->
  (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (earlier : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last (cursorFinal cursor)) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = cursorTrace cursor) ->
  PaperActivationStep left ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction right = action ->
  Not (controlled = transitionActor left) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} controlled (registry middle) = Just fiber ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
    (result : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace cursor) earlier left right later diamond **
      (NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (cursorTrace cursor) (swappedTrace result),
       UniqueRawNameInsertions name key world error value nameEq keyEq (swappedTrace result),
       lookupFiber @{nameEq} controlled (registry first) = Just fiber)))
o19AdvanceActivationControl {name} {key} {world} {error} {value} nameEq keyEq protocol cursor earlier left right later decomposition
  activation control action distinct fiber found =
  case o19ActivationControlReplay nameEq keyEq protocol (cursorTrace cursor) earlier left right later decomposition
    (cursorBundle cursor) activation control action distinct fiber found of
      (diamond ** (result, beforeFound)) =>
        (diamond ** (result **
          (NonEmptyAdjacentSwap (cursorTrace cursor) earlier left right later
            (AdjacentActivationOrchestration left right activation (o19ControlOrchestration right control action))
            diamond result (swappedTrace result) FiniteAdjacentSwapDone,
           uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq
             (FiniteAdjacentSwapStep (cursorTrace cursor) earlier left right later
               (AdjacentActivationOrchestration left right activation (o19ControlOrchestration right control action))
               diamond result (swappedTrace result) FiniteAdjacentSwapDone) (cursorUnique cursor),
           beforeFound)))

||| A native successful Remove must find an inactive source fiber. Recover
||| the exact installedness bit directly from the evaluator's remove guard.
export
0 o19NativeRemoveStartsUninstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (controlled : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction @{nameEq} @{keyEq} (ORemove controlled) before = Just (tag, afterState)) ->
  installedAt @{nameEq} controlled before = False
o19NativeRemoveStartsUninstalled nameEq keyEq controlled (MkSystemState ambient source) afterState tag checked =
  case removeSuccessView nameEq keyEq controlled ambient source tag afterState
    (checkedActionProjects nameEq keyEq (ORemove controlled) (MkSystemState ambient source) afterState tag checked) of
      MkRemoveSuccessView fiber found removable noChild =>
        case inactiveLifecycleWitness (fiberLifecycle fiber)
          (boolAndLeft (isInactive (fiberLifecycle fiber)) (not (hasChild @{nameEq} controlled source))
            (boolAndRight (retired fiber) (isInactive (fiberLifecycle fiber) && not (hasChild @{nameEq} controlled source)) removable)) of
              (outcome ** inactive) => trans (installedAtFound nameEq controlled (MkSystemState ambient source) fiber found)
                (trans (cong installed inactive) Refl)

||| A paper activation leaves its own actor installed, whereas native
||| removal needs an uninstalled actor at this SAME intermediate state.
||| No distinct-owner premise is needed in this orientation for Remove.
export
0 o19ActivationRemoveDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (controlled : name) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  PaperActivationStep left -> transitionAction right = ORemove controlled -> Not (controlled = transitionActor left)
o19ActivationRemoveDistinct {first} {middle} {last} nameEq keyEq controlled _ _
  (AlignedStep leftAction leftTag leftChecked _ (AlignedStep rightAction rightTag rightChecked _ AlignedEnd))
  activation rightExact same =
    case rightExact of
      Refl => uninhabited (trans (sym (o19NativeRemoveStartsUninstalled nameEq keyEq controlled middle last rightTag rightChecked))
        (replace {p = \actor => installedAt @{nameEq} actor middle = True}
          (sym (trans same (o19TransitionActorOwner (Fired nameEq keyEq leftAction leftTag leftChecked))))
          (o19ActivationEvolutionInstalled nameEq keyEq first middle leftAction leftTag leftChecked
            (installationEvolutionStep nameEq keyEq (actionOwner leftAction) leftAction leftTag first middle leftChecked) activation)))

||| Observe the control's authentic source fiber from the exact aligned
||| transition (root and child alike). Caller needs no lookup premise.
export
0 o19AlignedControlSourceFiber :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (controlled : name) ->
  {first, last : SystemState name key value world error} ->
  (step : Transition first last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions step NoTransitions) ->
  {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction step = action ->
  (fiber : Fiber name key value world error ** lookupFiber @{nameEq} controlled (registry first) = Just fiber)
o19AlignedControlSourceFiber {first = MkSystemState ambient source} {last} nameEq keyEq controlled _
  (AlignedStep actual tag checked _ AlignedEnd) LocalRetire action =
    case action of
      Refl => case retireSuccessView nameEq keyEq controlled ambient source tag last
        (checkedActionProjects nameEq keyEq (ORetire controlled) (MkSystemState ambient source) last tag checked) of
          MkRetireSuccessView fiber found => (fiber ** found)
o19AlignedControlSourceFiber {first = MkSystemState ambient source} {last} nameEq keyEq controlled _
  (AlignedStep actual tag checked _ AlignedEnd) LocalRemove action =
    case action of
      Refl => case removeSuccessView nameEq keyEq controlled ambient source tag last
        (checkedActionProjects nameEq keyEq (ORemove controlled) (MkSystemState ambient source) last tag checked) of
          MkRemoveSuccessView fiber found removable noChild => (fiber ** found)

||| A/O Remove on the current bundle needs neither an owner-exclusion nor
||| a caller-supplied lookup. Both are consequences of the actual pair.
export
0 o19ActivationRemoveReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  PaperActivationStep left -> (controlled : name) -> transitionAction right = ORemove controlled ->
  (fiber : Fiber name key value world error **
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
      (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond,
       lookupFiber @{nameEq} controlled (registry middle) = Just fiber,
       lookupFiber @{nameEq} controlled (registry first) = Just fiber)))
o19ActivationRemoveReplay nameEq keyEq protocol source earlier left right later decomposition bundle activation controlled action =
  finish (fst (o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle))
  where
    0 finish : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
      (fiber : Fiber name key value world error **
        (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
          (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond,
           lookupFiber @{nameEq} controlled (registry middle) = Just fiber,
           lookupFiber @{nameEq} controlled (registry first) = Just fiber)))
    finish aligned =
      case o19AlignedControlSourceFiber nameEq keyEq controlled right
        (snd (alignedAppendSplit (MoreTransitions left NoTransitions) (MoreTransitions right NoTransitions) aligned)) LocalRemove action of
        (fiber ** found) =>
          case o19ActivationControlReplay nameEq keyEq protocol source earlier left right later decomposition bundle activation LocalRemove action
            (o19ActivationRemoveDistinct nameEq keyEq controlled left right aligned activation action) fiber found of
              (diamond ** (result, beforeFound)) => (fiber ** (diamond ** (result, found, beforeFound)))
