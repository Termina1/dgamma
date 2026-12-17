module DGamma.L2R65CheckedRootFree

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| The native checked root birth authenticates the guard of its own
||| insertion source, independently of prior release history.
export
0 checkedRootFree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (before, after : SystemState name key value world error) ->
  (0 born : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) before = Just (OInsertTag, after)) ->
  rootDeclaredProvisionsFree name key world error value ke comp before = True
checkedRootFree ne ke root comp (MkSystemState ambient cells) after born =
  case foreignInsertPlanView ne ke root Root comp ambient cells OInsertTag after
    (checkedActionProjects ne ke (OInsert root Root comp) (MkSystemState ambient cells) after OInsertTag born) of
    MkForeignInsertPlanView _ guards => guards
