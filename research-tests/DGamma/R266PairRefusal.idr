module DGamma.R266PairRefusal

import DGamma.Calculus
import DGamma.CP3
import DGamma.R259PairRefusal
import DGamma.R265GuardFailure
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a local result at the reached cut. Keep the native reason and
||| distinguish the child-orchestration and lifecycle routes.
public export
data R266PairRefusal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (first : SystemState name key value world error) ->
  {middle, last : SystemState name key value world error} -> Transition middle last -> Type where
  R266OrchestrationRefused :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    R265GuardFailure nameEq keyEq root owner first right -> R266PairRefusal nameEq keyEq root owner first right
  R266ActivationRefused :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    R259PairRefusal nameEq keyEq first root right -> R266PairRefusal nameEq keyEq root owner first right
