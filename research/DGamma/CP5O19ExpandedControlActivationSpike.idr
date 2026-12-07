module DGamma.CP5O19ExpandedControlActivationSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19AdvanceObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5O20BlockResolverFrameSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| O20 already proves native resolver invariance for Retire (even active)
||| and Remove (native guarded inactivity). Use those laws on the actual
||| checked edge, not a block-wide nondependency premise or supplied view.
export
0 o19ControlResolverFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  {controlled : name} -> (action : Action name key value world error) -> O19LocalControl controlled action ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry afterState) =
    resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before)
o19ControlResolverFrame nameEq keyEq deps {controlled} _ LocalRetire before afterState tag checked =
  o20NativeRetirementResolverFrame nameEq keyEq deps controlled before afterState tag checked
o19ControlResolverFrame nameEq keyEq deps {controlled} _ LocalRemove before afterState tag checked =
  o20NativeRemovalResolverFrame nameEq keyEq deps controlled before afterState tag checked

||| Derive a checked earlier Begin from the actual later opening. A control
||| leaves a foreign opening fiber exact and leaves the resolver unchanged;
||| no dependency-disjointness or precomputed early application is required.
export
0 o19BeginBeforeLocalControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (first, middle, last : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, middle)) ->
  {controlled : name} -> O19LocalControl controlled action -> Not (actor = actionOwner action) ->
  BeginStep nameEq keyEq actor middle last -> registryWellFormed @{nameEq} @{keyEq} first = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (LBegin actor) LBeginTag
o19BeginBeforeLocalControl nameEq keyEq actor first middle last action tag checked control distinct opening wellFormed =
  case o20ObserveActualBegin nameEq keyEq actor middle last opening of
    MkO20BeginObservation component parent table view found resolution afterShape =>
      o19BeginAtResolvedState nameEq keyEq actor first component parent table view
        (trans (sym (systemLocalUpdateForeign nameEq actor (actionOwner action) distinct first middle
          (applyActionLocalUpdate nameEq keyEq action first middle tag (checkedActionProjects nameEq keyEq action first middle tag checked)))) found)
        (trans (sym (o19ControlResolverFrame nameEq keyEq (dependencies (componentDependencies component)) action control first middle tag checked)) resolution)
        wellFormed

||| Derive a checked earlier Iter or Finish across a native control. Use
||| actual captured-domain independence for effects, and O20's exact native
||| resolver equation for every dependency list. Neither is caller rechecked.
export
0 o19AdvanceBeforeLocalControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (first, middle, last : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag, rightTag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, middle)) ->
  (rightChecked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) middle = Just (rightTag, last)) ->
  {controlled : name} -> O19LocalControl controlled action -> Not (actionOwner action = actor) ->
  Either (rightTag = LIterTag) (rightTag = LFinishTag) ->
  TraceIndependent name key world error value keyEq
    (MoreTransitions (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked)
      (MoreTransitions (Fired {before = middle} {afterState = last} nameEq keyEq (LAdvance actor) rightTag rightChecked) NoTransitions)) ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (LAdvance actor) rightTag
o19AdvanceBeforeLocalControl {name} {key} {world} {error} {value} nameEq keyEq actor first middle last action tag rightTag checked rightChecked control distinct paper independent wellFormed =
  o19AdvanceBeforeActualObservedPair nameEq keyEq actor first middle last action tag rightTag checked rightChecked paper distinct independent
    (\deps => resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry first))
    (\deps => Refl)
    (\deps => o19ControlResolverFrame nameEq keyEq deps action control first middle tag checked) wellFormed

||| Dispatch the genuine earlier guard using the actual aligned step and
||| actual activation constructor. All three paper activation rules use
||| their checked equations, not retagged or guessed early edges.
export
0 o19ControlActivationEarly :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction left = action -> PaperActivationStep right ->
  Not (controlled = actionOwner (transitionAction right)) ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  TraceIndependent name key world error value keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right)
o19ControlActivationEarly {first} {middle} {last} nameEq keyEq _ _
  (AlignedStep leftAction leftTag leftChecked _ (AlignedStep rightAction rightTag rightChecked _ AlignedEnd))
  control leftExact activation distinct wellFormed independent =
    case leftExact of
      Refl => case activation of
        PaperBeginStep {actor} exact tag => case exact of
          Refl => case tag of
            Refl => o19BeginBeforeLocalControl nameEq keyEq actor first middle last leftAction leftTag leftChecked
              control (\same => distinct (sym (trans same (o19ControlOwner control)))) (MkBeginStep rightChecked) wellFormed
        PaperIterStep {actor} exact tag => case exact of
          Refl => o19AdvanceBeforeLocalControl nameEq keyEq actor first middle last leftAction leftTag rightTag leftChecked rightChecked
            control (\same => distinct (trans (sym (o19ControlOwner control)) same)) (Left tag) independent wellFormed
        PaperFinishStep {actor} exact tag => case exact of
          Refl => o19AdvanceBeforeLocalControl nameEq keyEq actor first middle last leftAction leftTag rightTag leftChecked rightChecked
            control (\same => distinct (trans (sym (o19ControlOwner control)) same)) (Right tag) independent wellFormed

||| Native O/A replay for Retire and Remove. Distinctness is the only
||| additional owner guard; earlier applicability, resolver, control lookup,
||| root/child external evidence and sealed suffix are all produced here.
export
0 o19ControlActivationReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, first, middle, last, finalState : SystemState name key value world error} ->
  (source : Transitions initial finalState) -> (earlier : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (later : Transitions last finalState) ->
  (appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction left = action -> PaperActivationStep right ->
  Not (controlled = transitionActor right) ->
  (fiber : Fiber name key value world error **
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
      (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond,
       lookupFiber @{nameEq} controlled (registry first) = Just fiber,
       lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber)))
o19ControlActivationReplay {first} nameEq keyEq protocol source earlier left right later decomposition bundle control labelled activation distinct =
  case o19SourcePairFacts nameEq keyEq protocol source earlier left right later decomposition bundle of
    (aligned, wellFormed, independent) =>
      finish aligned wellFormed independent
        (o19ControlActivationEarly nameEq keyEq left right aligned control labelled activation
          (\same => distinct (trans same (sym (o19TransitionActorOwner right)))) wellFormed independent)
  where
    0 seal : (fiber : Fiber name key value world error) ->
      (found : lookupFiber @{nameEq} controlled (registry first) = Just fiber) ->
      (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
      (outputFiber : Fiber name key value world error **
        (output : LocalRelationalDiamond name key world error value nameEq keyEq left right **
          (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later output,
           lookupFiber @{nameEq} controlled (registry first) = Just outputFiber,
           lookupFiber @{nameEq} controlled (registry (swappedMiddle output)) = Just outputFiber)))
    seal fiber found diamond =
      case o19LeftControlAfterSwap nameEq keyEq controlled left right diamond fiber found
        (\same => distinct (trans same (sym (o19TransitionActorOwner right)))) of
          (movedFound, movedAction, movedTag) =>
            (fiber ** (diamond ** (adjacentSwapSuffixSpike nameEq keyEq protocol source earlier left right later decomposition bundle diamond
              (SkipRightInternal (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions)
                (o19ActivationInternal nameEq (movedRight diamond) (movedRightActivationBranch diamond activation))
                (o19MatchLocalControl nameEq control left (movedLeft diamond) labelled (trans movedAction labelled)
                  fiber (fiberParent fiber) Refl found movedFound (MoreTransitions right NoTransitions) NoTransitions
                  (SkipLeftInternal right NoTransitions (o19ActivationInternal nameEq right activation) SameExternalOrchestrationEnd))),
              found, movedFound)))
    0 finish :
      (aligned : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions))) ->
      registryWellFormed @{nameEq} @{keyEq} first = True ->
      TraceIndependent name key world error value keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
      CheckedEarlyApplication name key world error value nameEq keyEq first (transitionAction right) (transitionTag right) ->
      (fiber : Fiber name key value world error **
        (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
          (AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond,
           lookupFiber @{nameEq} controlled (registry first) = Just fiber,
           lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber)))
    finish aligned wellFormed independent early =
      case o19AlignedControlSourceFiber nameEq keyEq controlled left
        (fst (alignedAppendSplit (MoreTransitions left NoTransitions) (MoreTransitions right NoTransitions) aligned)) control labelled of
        (fiber ** found) =>
          seal fiber found (orchestrationActivationDiamondSpike nameEq keyEq left right
            (Fired {before = first} {afterState = earlyApplicationFinal early} nameEq keyEq
              (transitionAction right) (transitionTag right) (earlyApplicationChecked early))
            aligned (AlignedStep (transitionAction right) (transitionTag right) (earlyApplicationChecked early) NoTransitions AlignedEnd)
            Refl Refl (o19ControlOrchestration left control labelled) activation
            (\same => distinct (trans (sym (o19ControlOwner control))
              (trans (sym (cong actionOwner labelled)) (trans (sym (o19TransitionActorOwner left)) same))))
            (\child, parent, component, inserted => void (o19ControlRejectsInsertion control child parent component (trans (sym labelled) inserted)))
            (\child, owner, component, inserted => void (o19ControlRejectsInsertion control child (ChildOf owner) component (trans (sym labelled) inserted)))
            wellFormed independent)
