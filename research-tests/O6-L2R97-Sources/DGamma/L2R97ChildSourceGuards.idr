module DGamma.L2R97ChildSourceGuards

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Read the checked Child5 insertion's source guards with the decisions
||| of that edge, independently of the moved Root's decisions.
export
0 childSourceGuards : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (child : Component Bool (\_ => Unit) Unit String) ->
  (source, born : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert 5 (ChildOf 2) child) source = Just (OInsertTag, born)) ->
  (lookupFiber @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry source) = Nothing,
   (parentPresent @{ne} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
     (ChildOf 2) (registry source) &&
    provisionsDisjointFrom @{ke} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
     (componentProvisions child) (bindings (registry source))) = True)
childSourceGuards ne ke child (MkSystemState ambient cells) born actual =
  case foreignInsertPlanView ne ke 5 (ChildOf 2) child ambient cells OInsertTag born
    (checkedActionProjects ne ke (OInsert 5 (ChildOf 2) child) (MkSystemState ambient cells) born OInsertTag actual) of
      MkForeignInsertPlanView absent guards => (absent, guards)
