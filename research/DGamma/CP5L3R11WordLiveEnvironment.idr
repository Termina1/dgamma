module DGamma.CP5L3R11WordLiveEnvironment

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable live environment of an exact action word, without choosing
||| any scanner classifications or matching any generated registrations.
public export
l3r11WordLiveEnvironment :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> Nat -> GenerationEnvironment name ->
  List (Action name key value world error) -> GenerationEnvironment name
l3r11WordLiveEnvironment nameEq ordinal live [] = live
l3r11WordLiveEnvironment nameEq ordinal live (action :: actions) =
  l3r11WordLiveEnvironment nameEq (S ordinal)
    (advanceGenerationEnvironment @{nameEq} ordinal action live) actions
