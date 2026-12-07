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
