module DGamma.R259ActivationReadBack

import DGamma.Calculus
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation

%default total
%unbound_implicits off

public export
0 r259ActivationReadBack : {name, key, world, error : Type} -> {value : key -> Type} ->
  {request : Action name key value world error} -> {tag : RuleTag} ->
  (kind : R259ActivationKind request tag) -> r259ReadActivation request tag = Just kind
r259ActivationReadBack (R259Begin _) = Refl
r259ActivationReadBack (R259Iter _) = Refl
r259ActivationReadBack (R259Finish _) = Refl
