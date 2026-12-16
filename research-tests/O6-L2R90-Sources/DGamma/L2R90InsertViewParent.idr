module DGamma.L2R90InsertViewParent

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Read only the parent-present conjunct from the general indexed native
||| Insert view. No new state or specialized Child5 success is proposed.
export
0 insertViewParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (comp : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {tag : RuleTag} -> {after : SystemState name key value world error} ->
  (0 plan : ForeignInsertPlanView name key world error value ne ke actor parent comp ambient source tag after) ->
  parentPresent @{ne} {name} {key} {world} {error} {value} parent source = True
insertViewParent {name} {key} {world} {error} {value} ne ke actor parent comp ambient source
    (MkForeignInsertPlanView absent guards) =
  leftTrue (parentPresent @{ne} {name} {key} {world} {error} {value} parent source)
    (provisionsDisjointFrom @{ke} {name} {key} {world} {error} {value} (componentProvisions comp) (bindings source)) guards
  where
    0 leftTrue : (l, r : Bool) -> (0 both : (l && r) = True) -> l = True
    leftTrue True r both = Refl
    leftTrue False r both = absurd both
