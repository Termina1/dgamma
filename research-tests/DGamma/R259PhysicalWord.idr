module DGamma.R259PhysicalWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail

%default total
%unbound_implicits off

public export
data R259PhysicalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  Transitions initial final -> Nat -> List (Action name key value world error, RuleTag) -> Type where
  R259PhysicalNil : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} -> {at : Nat} ->
    R259PhysicalWord tape at []
  R259PhysicalCons : {name, key, world, error : Type} -> {value : key -> Type} ->
    {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} -> {at : Nat} ->
    {request : Action name key value world error} -> {tag : RuleTag} -> {rest : List (Action name key value world error, RuleTag)} ->
    R239MeasuredSite request tag at tape -> R259PhysicalWord tape (S at) rest -> R259PhysicalWord tape at ((request, tag) :: rest)
