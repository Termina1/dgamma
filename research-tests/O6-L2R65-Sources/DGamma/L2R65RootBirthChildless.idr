module DGamma.L2R65RootBirthChildless

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4DeletionChildlessInvariant
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Root insertion never adds a parent pointer. Its genuine source
||| absence can itself establish the scanned name's childlessness.
export
0 rootBirthChildless : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (selected, inserted : name) ->
  (comp : Component key value world error) -> (before, after : SystemState name key value world error) ->
  (0 born : checkedApplyAction {name} {key} {value} {world} {error} @{ne} @{ke}
    (OInsert inserted Root comp) before = Just (OInsertTag, after)) ->
  (0 previously : (0 absent : lookupFiber {name} {key} {value} {world} {error} @{ne}
    inserted (registry before) = Nothing) -> hasChild {name} {key} {value} {world} {error} @{ne}
      selected (registry before) = False) ->
  hasChild {name} {key} {value} {world} {error} @{ne} selected (registry after) = False
rootBirthChildless ne ke selected inserted comp (MkSystemState ambient cells) after born previously =
  case foreignInsertPlanView ne ke inserted Root comp ambient cells OInsertTag after
    (checkedActionProjects ne ke (OInsert inserted Root comp) (MkSystemState ambient cells) after OInsertTag born) of
    MkForeignInsertPlanView absent _ =>
      hasChildInsertFalse ne selected inserted comp Root cells absent different (previously absent)
  where
    0 different : Not (the (Parent name) Root = ChildOf selected)
    different Refl impossible
