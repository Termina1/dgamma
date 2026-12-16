module DGamma.CP5L3R48CheckedForeignLookup

import DGamma.Calculus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Foreign actions frame the whole actor row, not the ambient world or
||| the committed dependency payloads that the next stage will actually see.
public export
0 l3r48CheckedForeignLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState) ->
  Not (selected = actionOwner action) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState) =
    lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)
l3r48CheckedForeignLookup nameEq keyEq selected before afterState action tag checked distinct =
  systemLocalUpdateForeign nameEq selected (actionOwner action) distinct before afterState
    (applyActionLocalUpdate nameEq keyEq action before afterState tag
      (checkedActionProjects nameEq keyEq action before afterState tag checked))
