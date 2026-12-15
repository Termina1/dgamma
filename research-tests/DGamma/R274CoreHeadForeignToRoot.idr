module DGamma.R274CoreHeadForeignToRoot

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionRetainedAction
import DGamma.CP5O19AdjacentReplayProducerSpike

%default total
%unbound_implicits off

||| Root-free core heads are foreign to an already present Root distinct
||| from the owner. A yielded Insert cannot reuse its occupied name;
||| a child control must read ChildOf owner, not that Root row.
public export
0 r274CoreHeadForeignToRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {first, next, end : SystemState name key value world error} ->
  (request : Action name key value world error) -> (tag : RuleTag) ->
  (equation : checkedApplyAction @{nameEq} @{keyEq} request first = Just (tag, next)) ->
  {rest : Transitions next end} ->
  ActorLifecycleCore nameEq owner (MoreTransitions (Fired {before = first} {afterState = next} nameEq keyEq request tag equation) rest) ->
  Not (root = owner) -> (row : Fiber name key value world error) -> fiberParent row = Root ->
  lookupFiber @{nameEq} root (registry first) = Just row -> Not (root = actionOwner request)
r274CoreHeadForeignToRoot {nameEq} {keyEq} {first} {next} request tag eq (CoreLifecycleStep _ _ _ actor _) distinct row parent found same =
  distinct (trans same (trans (sym (o19TransitionActorOwner (Fired {before = first} {afterState = next} nameEq keyEq request tag eq))) actor))
r274CoreHeadForeignToRoot {nameEq} {keyEq} {first} {next} {root} request tag eq
    (CoreYieldedRegistrationStep {child} {selected} {component} _ _ yielded _) distinct row parent found same =
  nothingIsNotJust (trans (sym (successfulInsertAbsent nameEq keyEq child (ChildOf selected) component first next tag
    (checkedActionProjects nameEq keyEq (OInsert child (ChildOf selected) component) first next tag
      (replace {p = \action => checkedApplyAction @{nameEq} @{keyEq} action first = Just (tag, next)} yielded eq))))
    (replace {p = \n => lookupFiber @{nameEq} n (registry first) = Just row}
      (trans same (cong actionOwner yielded)) found))
r274CoreHeadForeignToRoot {nameEq} {first} request tag eq
    (CoreChildRetireStep _ _ child childRow childFound childParent controlled _) distinct row parent found same =
  contradiction (trans (sym parent) (trans (cong fiberParent (justInjective (trans
    (sym (replace {p = \n => lookupFiber @{nameEq} n (registry first) = Just row} (trans same (cong actionOwner controlled)) found))
    childFound))) childParent))
  where
    0 contradiction : Root {name} = ChildOf owner -> Void
    contradiction Refl impossible
r274CoreHeadForeignToRoot {nameEq} {first} request tag eq
    (CoreChildRemoveStep _ _ child childRow childFound childParent controlled _) distinct row parent found same =
  contradiction (trans (sym parent) (trans (cong fiberParent (justInjective (trans
    (sym (replace {p = \n => lookupFiber @{nameEq} n (registry first) = Just row} (trans same (cong actionOwner controlled)) found))
    childFound))) childParent))
  where
    0 contradiction : Root {name} = ChildOf owner -> Void
    contradiction Refl impossible
