module DGamma.R257InteriorWord

import DGamma.Calculus
import DGamma.R257InteriorLabel

%default total
%unbound_implicits off

||| Explicit head-first observation for the dependent trail induction.
public export
r257InteriorWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  List (Action name key value world error) -> Bool
r257InteriorWord [] = True
r257InteriorWord (head :: tail) = r257InteriorLabel head && r257InteriorWord tail
