module DGamma.L2R85CheckedInsertGuards

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Read the actual name and provision checks off a successful native Insert.
export
0 checkedInsertGuards : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (comp : Component key value world error) -> (a, b : SystemState name key value world error) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert actor parent comp) a = Just (OInsertTag, b)) ->
  (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry a) = Nothing,
   provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value}
     (componentProvisions comp) (bindings (registry a)) = True)
checkedInsertGuards {name} {key} {world} {error} {value} ne ke actor parent comp (MkSystemState ambient cells) b checked =
  case foreignInsertPlanView ne ke actor parent comp ambient cells OInsertTag b
    (checkedActionProjects ne ke (OInsert actor parent comp) (MkSystemState ambient cells) b OInsertTag checked) of
    MkForeignInsertPlanView absent guards => (absent,
      tailPermission (parentPresent @{ne} {name} {key} {world} {error} {value} parent cells)
        (provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} (componentProvisions comp) (bindings cells)) guards)
  where
    0 tailPermission : (parentOK, provisionsOK : Bool) -> (0 both : (parentOK && provisionsOK) = True) -> provisionsOK = True
    tailPermission True _ both = both
    tailPermission False _ both = absurd both
