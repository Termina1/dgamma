module DGamma.R265CheckedFinishActive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R265ActiveAt
import DGamma.R265ReadActiveAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Both empty and effectful Finish land Active. Invert the actual
||| checked edge through the production advance-structure theorem.
public export
0 r265CheckedFinishActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (before, next : SystemState name key value world error) ->
  checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) before = Just (LFinishTag, next) ->
  R265ActiveAt nameEq owner next
r265CheckedFinishActive nameEq keyEq owner before next checked =
  case advanceStructureTheorem nameEq keyEq owner before next LFinishTag
    (checkedActionProjects nameEq keyEq (LAdvance owner) before next LFinishTag checked) of
    FinishAdvance _ _ _ active => r265ReadActiveAt nameEq owner next active
