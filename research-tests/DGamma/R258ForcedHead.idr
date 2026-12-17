module DGamma.R258ForcedHead

import DGamma.Calculus
import DGamma.CP3
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual cell of a nonempty ordered bundle. Insertion extends the
||| suffix history; the two root controls keep it and require prior membership.
public export
data R258ForcedHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {coreStart, coreEnd : SystemState name key value world error} ->
  (core : Transitions coreStart coreEnd) -> (prior : List name) ->
  {first, next, final : SystemState name key value world error} ->
  Transition first next -> Transitions next final -> Type where
  R258InsertHead :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} ->
    {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
    {core : Transitions coreStart coreEnd} -> {prior : List name} ->
    {step : Transition first next} -> {rest : Transitions next final} ->
    (root : name) -> (component : Component key value world error) ->
    (0 action : transitionAction step = OInsert root Root component) ->
    (0 reason : AttachedReason nameEq owner core prior component) ->
    (0 tail : OrderedForcedRootBundle nameEq owner core (root :: prior) rest) ->
    R258ForcedHead nameEq owner core prior step rest
  R258RetireHead :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} ->
    {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
    {core : Transitions coreStart coreEnd} -> {prior : List name} ->
    {step : Transition first next} -> {rest : Transitions next final} ->
    (root : name) -> (fiber : Fiber name key value world error) ->
    (0 member : Elem root prior) ->
    (0 found : lookupFiber @{nameEq} root (registry first) = Just fiber) ->
    (0 parent : fiberParent fiber = Root) ->
    (0 action : transitionAction step = ORetire root) ->
    (0 tail : OrderedForcedRootBundle nameEq owner core prior rest) ->
    R258ForcedHead nameEq owner core prior step rest
  R258RemoveHead :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} ->
    {coreStart, coreEnd, first, next, final : SystemState name key value world error} ->
    {core : Transitions coreStart coreEnd} -> {prior : List name} ->
    {step : Transition first next} -> {rest : Transitions next final} ->
    (root : name) -> (fiber : Fiber name key value world error) ->
    (0 member : Elem root prior) ->
    (0 found : lookupFiber @{nameEq} root (registry first) = Just fiber) ->
    (0 parent : fiberParent fiber = Root) ->
    (0 action : transitionAction step = ORemove root) ->
    (0 tail : OrderedForcedRootBundle nameEq owner core prior rest) ->
    R258ForcedHead nameEq owner core prior step rest
