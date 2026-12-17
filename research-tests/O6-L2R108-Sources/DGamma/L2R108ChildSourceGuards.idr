module DGamma.L2R108ChildSourceGuards

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Read the checked chosen child insertion's source guards with the decisions
||| of that edge, independently of the moved Root's decisions.
export
0 childSourceGuards : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) -> (owner, chosen : name) ->
  (child : Component key value world error) ->
  (source, born : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert chosen (ChildOf owner) child) source = Just (OInsertTag, born)) ->
  (lookupFiber @{ne} {name} {key} {world} {error} {value}
    chosen (registry source) = Nothing,
   (parentPresent @{ne} {name} {key} {world} {error} {value}
     (ChildOf owner) (registry source) &&
    provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
     (componentProvisions child) (bindings (registry source))) = True)
childSourceGuards {name} {key} {world} {error} {value} ne ke owner chosen child (MkSystemState ambient cells) born actual =
  case foreignInsertPlanView ne ke chosen (ChildOf owner) child ambient cells OInsertTag born
    (checkedActionProjects ne ke (OInsert chosen (ChildOf owner) child) (MkSystemState ambient cells) born OInsertTag actual) of
      MkForeignInsertPlanView absent guards => (absent, guards)
