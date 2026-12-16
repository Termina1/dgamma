module DGamma.CP5L3R64ProgramRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramWord
import Decidable.Equality

%default total
%unbound_implicits off

||| One additional invariant of the original's physical inventory. The
||| installed running/active cases read the component and exact residual
||| from the one observed row. Unloading intentionally says nothing about
||| its word: a landing is not a matched head, and the next close erases it.
public export
l3r64ProgramRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  List (L3R61Forward whole) -> Maybe (Fiber name key value world error) -> Type
l3r64ProgramRow _ _ _ letters Nothing = letters = []
l3r64ProgramRow _ _ _ letters (Just (MkFiber _ _ _ _ (Inactive _))) = letters = []
l3r64ProgramRow nameEq keyEq actor letters (Just (MkFiber component _ _ _ (Reloading rest _ _))) =
  L3R64ProgramWord nameEq keyEq actor component (componentProgram component) rest letters
l3r64ProgramRow nameEq keyEq actor letters (Just (MkFiber component _ _ _ (Active _ _))) =
  L3R64ProgramWord nameEq keyEq actor component (componentProgram component) [] letters
l3r64ProgramRow _ _ _ _ (Just (MkFiber _ _ _ _ (Unloading _ _ _))) = ()
