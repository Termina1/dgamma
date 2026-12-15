module DGamma.R259PairRefusal

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import Decidable.Equality

%default total
%unbound_implicits off

public export
data R259PairRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (first : SystemState name key value world error) ->
  (root : name) -> {middle, last : SystemState name key value world error} -> Transition middle last -> Type where
  R259PairExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, middle, last : SystemState name key value world error} ->
    {root : name} -> {right : Transition middle last} ->
    (0 external : RootOrchestrationStep nameEq right) ->
    R259PairRefusal nameEq keyEq first root right
  R259PairUnsupported : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, middle, last : SystemState name key value world error} ->
    {root : name} -> {right : Transition middle last} ->
    (0 internal : Not (RootOrchestrationStep nameEq right)) ->
    (0 unsupported : r259ReadActivation (transitionAction right) (transitionTag right) = Nothing) ->
    R259PairRefusal nameEq keyEq first root right
  R259PairCollision : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, middle, last : SystemState name key value world error} ->
    {root : name} -> {right : Transition middle last} ->
    R259ActivationKind (transitionAction right) (transitionTag right) ->
    (0 equalName : transitionActor right = root) ->
    R259PairRefusal nameEq keyEq first root right
  R259PairMissing : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, middle, last : SystemState name key value world error} ->
    {root : name} -> {right : Transition middle last} ->
    R259ActivationKind (transitionAction right) (transitionTag right) ->
    (0 differentActor : Not (transitionActor right = root)) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) first = Nothing) ->
    R259PairRefusal nameEq keyEq first root right
  R259PairChanged : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {first, middle, last : SystemState name key value world error} ->
    {root : name} -> {right : Transition middle last} ->
    R259ActivationKind (transitionAction right) (transitionTag right) ->
    (0 differentActor : Not (transitionActor right = root)) ->
    (actual : RuleTag) -> (end : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{nameEq} @{keyEq} (transitionAction right) first = Just (actual, end)) ->
    (0 differentRule : Not (actual = transitionTag right)) ->
    R259PairRefusal nameEq keyEq first root right
