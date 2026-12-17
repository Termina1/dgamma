module DGamma.CP5L3R48DivertUnloads

import DGamma.Calculus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native separate LDivert must have its own Divert tag and enter Unloading.
public export
0 l3r48DivertUnloads :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} (LDivert actor) before = Just (tag, afterState) ->
  unloadingEndpoint @{nameEq} actor afterState = True
l3r48DivertUnloads nameEq keyEq actor before afterState tag checked =
  case successfulLDivertTag nameEq keyEq actor before afterState tag
    (checkedActionProjects nameEq keyEq (LDivert actor) before afterState tag checked) of
    Refl => divertUnloading (abortDivertStructureTheorem nameEq keyEq actor before afterState
      (checkedActionProjects nameEq keyEq (LDivert actor) before afterState LDivertTag checked))
