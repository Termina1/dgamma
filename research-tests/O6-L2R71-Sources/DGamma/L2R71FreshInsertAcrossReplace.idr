module DGamma.L2R71FreshInsertAcrossReplace

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration

%default total
%unbound_implicits off

||| Follow a real insertion through a distinct-key replacement. The order
||| of bindings is exact; the new absence comes from the original native
||| insertion, not from an extra premise or from re-evaluating Insert guards.
export
0 freshInsertAcrossReplace : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, inserted : name) ->
  (0 foreign : Not (actor = inserted)) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (a, b : SystemState name key value world error) -> (payload : Fiber name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert inserted parent component) a = Just (OInsertTag, b)) ->
  (absent : lookupFiber @{ne} inserted (replaceBinding @{ne} actor payload (registry a)) = Nothing **
    bindings (replaceBinding @{ne} actor payload (registry b)) =
    bindings (insertBinding @{ne} inserted (freshFiber component parent) (replaceBinding @{ne} actor payload (registry a)) absent))
freshInsertAcrossReplace {name} {key} {world} {error} {value} ne ke actor inserted foreign parent component
    (MkSystemState ambient (MkCoeffectContext entries unique)) b payload actual =
  case foreignInsertPlanView ne ke inserted parent component ambient (MkCoeffectContext entries unique) OInsertTag b
    (checkedActionProjects ne ke (OInsert inserted parent component) (MkSystemState ambient (MkCoeffectContext entries unique))
      b OInsertTag actual) of
    MkForeignInsertPlanView absent _ =>
      (trans (lookupReplaceOther @{ne} inserted actor (\same => foreign (sym same)) payload (MkCoeffectContext entries unique)) absent **
       commute (decEq @{ne} actor inserted) Refl)
  where
    0 commute : (decision : Dec (actor = inserted)) -> (0 read : decEq @{ne} actor inserted = decision) ->
      replaceEntries @{ne} actor payload (Bind inserted (freshFiber component parent) :: entries) =
      Bind inserted (freshFiber component parent) :: replaceEntries @{ne} actor payload entries
    commute (Yes same) read = void (foreign same)
    commute (No other) read = rewrite read in Refl
