module DGamma.R271JoinedForcing

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R247InspectOwnerCore

%default total
%unbound_implicits off

||| Outcome of the exact native same-window forcing attempt. A crossed
||| selection refutes this selection duty, not other possible grammars.
||| Failure of the native core classifier is recorded as an observation.
public export
data R271JoinedForcing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, bound, final : SystemState name key value world error} ->
  Transitions first bound -> Transitions first final -> Type -> Type where
  R271OwnerNotClassified :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} -> {first, bound, final : SystemState name key value world error} ->
    {core : Transitions first bound} -> {joined : Transitions first final} -> {fit : Type} ->
    (0 observed : r247InspectOwnerCore nameEq owner core = Nothing) -> R271JoinedForcing nameEq owner core joined fit
  R271ExactSelectionOutside :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} -> {first, bound, final : SystemState name key value world error} ->
    {core : Transitions first bound} -> {joined : Transitions first final} -> {fit : Type} ->
    (0 certified : ActorLifecycleCore nameEq owner core) -> (0 cannotFit : Not fit) ->
    R271JoinedForcing nameEq owner core joined fit
  R271NativeJoinedGrammar :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {owner : name} -> {first, bound, final : SystemState name key value world error} ->
    {core : Transitions first bound} -> {joined : Transitions first final} -> {fit : Type} ->
    (0 certified : ActorLifecycleCore nameEq owner core) -> (0 fits : fit) ->
    (0 grammar : ActorLifecycleOnly nameEq owner joined) -> R271JoinedForcing nameEq owner core joined fit
