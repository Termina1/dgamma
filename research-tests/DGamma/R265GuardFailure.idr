module DGamma.R265GuardFailure

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import Decidable.Equality

%default total
%unbound_implicits off

||| Refusal for precisely this reached edge and early cut. The Leave
||| case means outside the supported orientations, not a failed LTS rule.
public export
data R265GuardFailure :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (first : SystemState name key value world error) ->
  {middle, last : SystemState name key value world error} -> Transition middle last -> Type where
  R265EarlyMissing :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) first = Nothing) ->
    R265GuardFailure nameEq keyEq root owner first right
  R265EarlyTagChanged :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (tag : RuleTag) -> (end : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) first = Just (tag, end)) ->
    (0 changed : Not (tag = transitionTag right)) -> R265GuardFailure nameEq keyEq root owner first right
  R265SameActor :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (0 collision : transitionActor right = root) -> R265GuardFailure nameEq keyEq root owner first right
  R265OwnLicensor :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (child : name) -> (payload : Component key value world error) ->
    (0 request : transitionAction right = OInsert child (ChildOf owner) payload) -> (0 collision : owner = root) ->
    R265GuardFailure nameEq keyEq root owner first right
  R265ControlNotChildOf :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (child : name) -> {action : Action name key value world error} -> O19LocalControl child action ->
    (0 request : transitionAction right = action) -> (row : Fiber name key value world error) ->
    (0 found : lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry middle) = Just row) ->
    (0 parent : Not (fiberParent row = ChildOf owner)) -> R265GuardFailure nameEq keyEq root owner first right
  R265LeaveOutsideOrientation :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (0 request : transitionAction right = LLeave owner) ->
    (0 notActivation : r259ReadActivation (transitionAction right) (transitionTag right) = Nothing) ->
    R265GuardFailure nameEq keyEq root owner first right
