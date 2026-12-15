module DGamma.CP5L3R13ControlRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R13ControlHead
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Walk the actual transitions sequentially. `site` and `live` describe the
||| preceding prefix; the original-domain roster starts at zero and empty.
public export
0 l3r13ControlRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> Nat -> GenerationEnvironment name -> Transitions first end ->
  List (Nat, Bool, RegistrationGeneration name)
l3r13ControlRoster nameEq site live NoTransitions = []
l3r13ControlRoster nameEq site live (MoreTransitions {first} step rest) =
  l3r13ControlHead nameEq site live first (transitionAction step) ++
  l3r13ControlRoster nameEq (S site)
    (advanceGenerationEnvironment @{nameEq} site (transitionAction step) live) rest
