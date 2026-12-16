module DGamma.L2R72CheckedInsertTag

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Successful insertion has its native tag. Eliminate the checked edge
||| through its raw insert view rather than assuming a tag discriminator.
export
0 checkedInsertTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (comp : Component key value world error) -> (before, after : SystemState name key value world error) ->
  (tag : RuleTag) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert actor parent comp) before = Just (tag, after)) ->
  tag = OInsertTag
checkedInsertTag ne ke actor parent comp (MkSystemState ambient cells) after tag actual =
  case foreignInsertPlanView ne ke actor parent comp ambient cells tag after
    (checkedActionProjects ne ke (OInsert actor parent comp) (MkSystemState ambient cells) after tag actual) of
    MkForeignInsertPlanView _ _ => Refl
