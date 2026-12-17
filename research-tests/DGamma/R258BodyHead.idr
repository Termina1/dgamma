module DGamma.R258BodyHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258ForcedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinguish no wrapper, an empty wrapper, and a real native head. The
||| nonempty branch retains the owning core/body split by its result index.
public export
data R258BodyHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, final : SystemState name key value world error} -> Transitions first final -> Type where
  R258BareCore :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} ->
    {first, final : SystemState name key value world error} ->
    (core : Transitions first final) ->
    (0 grammar : ActorLifecycleCore nameEq owner core) -> R258BodyHead nameEq owner core
  R258EmptyBundle :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} ->
    {first, final : SystemState name key value world error} ->
    (core : Transitions first final) ->
    (0 grammar : ActorLifecycleCore nameEq owner core) ->
    R258BodyHead nameEq owner (appendTransitions core NoTransitions)
  R258NonemptyBundle :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} ->
    {first, cut, next, final : SystemState name key value world error} ->
    (core : Transitions first cut) ->
    (0 grammar : ActorLifecycleCore nameEq owner core) ->
    (step : Transition cut next) -> (rest : Transitions next final) ->
    (0 ordered : OrderedForcedRootBundle nameEq owner core [] (MoreTransitions step rest)) ->
    (0 head : R258ForcedHead nameEq owner core [] step rest) ->
    R258BodyHead nameEq owner (appendTransitions core (MoreTransitions step rest))
