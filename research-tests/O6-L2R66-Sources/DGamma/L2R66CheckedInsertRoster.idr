module DGamma.L2R66CheckedInsertRoster

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.L2R66DeclarationRoster

%default total
%unbound_implicits off

||| Native insertion prepends that action's own declared row. This is a
||| projection of the native view, not a reconstruction of its registry.
export
0 checkedInsertRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (comp : Component key value world error) -> (before, after : SystemState name key value world error) ->
  (0 done : checkedApplyAction @{ne} @{ke} (OInsert actor parent comp) before = Just (OInsertTag, after)) ->
  declarationRoster {name} {key} {world} {error} {value} (bindings (registry after)) =
  (actor, dependencies (componentProvisions comp)) ::
    declarationRoster {name} {key} {world} {error} {value} (bindings (registry before))
checkedInsertRoster {name} {key} {world} {error} {value} ne ke actor parent comp (MkSystemState ambient cells) after done =
  case foreignInsertPlanView ne ke actor parent comp ambient cells OInsertTag after
    (checkedActionProjects ne ke (OInsert actor parent comp) (MkSystemState ambient cells) after OInsertTag done) of
      MkForeignInsertPlanView absent _ =>
        cong (declarationRoster {name} {key} {world} {error} {value})
          (insertBindingRuntimeBindings ne actor (freshFiber comp parent) cells absent)
