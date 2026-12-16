module DGamma.CP5L3R17FreshAtCheckedInsert

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Start a resident frame only at the actual successful insertion. The
||| prior cell was absent and the new cell is exactly the fresh birth payload.
public export
0 l3r17FreshAtCheckedInsert :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} (OInsert selected parent component) before = Just (tag, afterState) ->
  ( lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
      selected (registry before) = Nothing,
    lookupFiber @{nameEq} {key = key} {value = value} {world = world} {error = error}
      selected (registry afterState) = Just (freshFiber component parent))
l3r17FreshAtCheckedInsert nameEq keyEq selected parent component
  (MkSystemState ambient source) afterState tag checked =
    case foreignInsertPlanView nameEq keyEq selected parent component ambient source tag afterState
      (checkedActionProjects nameEq keyEq (OInsert selected parent component)
        (MkSystemState ambient source) afterState tag checked) of
      MkForeignInsertPlanView absent _ =>
        (absent, lookupInserted @{nameEq} selected (freshFiber component parent) source absent)
