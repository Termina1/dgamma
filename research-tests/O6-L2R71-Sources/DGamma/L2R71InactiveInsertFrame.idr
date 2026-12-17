module DGamma.L2R71InactiveInsertFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Native insertion authenticates the absence and the actual new cells.
||| For any foreign actor, its row and its target query are unchanged.
export
0 inactiveInsertFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, inserted : name) ->
  (0 foreign : Not (actor = inserted)) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (a, b : SystemState name key value world error) -> (row : Fiber name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert inserted parent component) a = Just (OInsertTag, b)) ->
  (worldState b = worldState a,
   lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry b) = lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry a),
   targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} row (registry b) = targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} row (registry a))
inactiveInsertFrame {name} {key} {world} {error} {value} ne ke actor inserted foreign parent component
    (MkSystemState ambient cells) b row actual =
  case foreignInsertPlanView ne ke inserted parent component ambient cells OInsertTag b
    (checkedActionProjects ne ke (OInsert inserted parent component) (MkSystemState ambient cells) b OInsertTag actual) of
    MkForeignInsertPlanView absent _ =>
      (Refl, lookupInsertOther @{ne} actor inserted foreign (freshFiber component parent) cells absent,
       viewFrame row absent)
  where
    0 viewFrame : (fiber : Fiber name key value world error) ->
      (0 absent : lookupFiber @{ne} {name} {key} {world} {error} {value} inserted cells = Nothing) ->
      targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} fiber (insertBinding @{ne} inserted (freshFiber component parent) cells absent) =
        targetFiber @{ne} @{ke} {name} {key} {world} {error} {value} fiber cells
    viewFrame (MkFiber comp home False table life) absent =
      resolveViewInactiveInsert {name} {key} {world} {error} {value} ne ke
        (dependencies (componentDependencies comp)) inserted component parent cells absent
    viewFrame (MkFiber comp home True table life) absent = Refl
