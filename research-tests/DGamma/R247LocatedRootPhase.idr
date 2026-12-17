module DGamma.R247LocatedRootPhase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.R247LocatedCheckedEquation
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect root eligibility at its own reached location, independently of
||| an earlier forcing-release witness or any borrowed original guard.
public export
0 r247LocatedRootPhase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (component : Component key value world error) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  (lookupFiber @{nameEq} {name} {key} {value} {world} {error} root (registry (actionBeforeState birth)) = Nothing,
   provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component) (bindings (registry (actionBeforeState birth))) = True,
   transitionTag (locatedTransition birth) = OInsertTag)
r247LocatedRootPhase {name} {key} {world} {error} {value} nameEq keyEq root component aligned birth =
  atCut (actionBeforeState birth) (actionAfterState birth) (transitionTag (locatedTransition birth))
    (r247LocatedCheckedEquation nameEq keyEq aligned birth)
  where
    0 atCut : (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
      checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) before = Just (tag, afterState) ->
      (lookupFiber @{nameEq} {name} {key} {value} {world} {error} root (registry before) = Nothing,
       provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component) (bindings (registry before)) = True, tag = OInsertTag)
    atCut (MkSystemState ambient source) afterState tag checked =
      case foreignInsertPlanView nameEq keyEq root Root component ambient source tag afterState
          (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState ambient source) afterState tag checked) of
        MkForeignInsertPlanView absent guard => (absent, guard, Refl)
