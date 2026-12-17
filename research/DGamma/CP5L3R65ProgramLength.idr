module DGamma.CP5L3R65ProgramLength

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramWord
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinguish the exact empty program from a completed nonempty word,
||| by reading the R64 literal program constructors (not the R62 count).
public export
0 l3r65ProgramLength :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} ->
  {code : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {letters : List (L3R61Forward whole)} ->
  L3R64ProgramWord nameEq keyEq actor component code [] letters -> length letters = length code
l3r65ProgramLength (L3R64WordEnd _ _ _ _) = Refl
l3r65ProgramLength (L3R64WordHead _ _ _ _ _ _ _ _ tail) = cong S (l3r65ProgramLength tail)
