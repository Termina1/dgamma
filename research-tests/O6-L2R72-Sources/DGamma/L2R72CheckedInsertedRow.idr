module DGamma.L2R72CheckedInsertedRow

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| The inserted row is read from the actual checked target, not supplied
||| as an extra postcondition or compared using a fiber equality decider.
export
0 checkedInsertedRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (comp : Component key value world error) -> (before, after : SystemState name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert actor parent comp) before = Just (OInsertTag, after)) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} actor (registry after) = Just (freshFiber comp parent)
checkedInsertedRow ne ke actor parent comp (MkSystemState ambient cells) after actual =
  case foreignInsertPlanView ne ke actor parent comp ambient cells OInsertTag after
    (checkedActionProjects ne ke (OInsert actor parent comp) (MkSystemState ambient cells) after OInsertTag actual) of
    MkForeignInsertPlanView absent _ => lookupInserted @{ne} actor (freshFiber comp parent) cells absent
