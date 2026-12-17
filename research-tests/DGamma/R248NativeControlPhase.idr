module DGamma.R248NativeControlPhase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247ControlPhase
import DGamma.R247LocatedCheckedEquation
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive both the authentic pre-cut row and its native phase from the
||| checked edge. Retire sets the retired bit to true; Remove proves its guard.
public export
0 r248NativeControlPhase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (selected : name) -> {action : Action name key value world error} ->
  (control : O19LocalControl selected action) -> (hit : LocatedActionOccurrence action tape) ->
  (row : Fiber name key value world error **
    (lookupFiber @{nameEq} selected (registry (actionBeforeState hit)) = Just row,
     R247ControlPhase nameEq control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit)) row))
r248NativeControlPhase {name} {key} {world} {error} {value} nameEq keyEq aligned selected control hit =
  readPhase control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit))
    (r247LocatedCheckedEquation nameEq keyEq aligned hit)
  where
    0 readPhase : {request : Action name key value world error} -> (which : O19LocalControl selected request) ->
      (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
      checkedApplyAction @{nameEq} @{keyEq} request before = Just (tag, afterState) ->
      (row : Fiber name key value world error **
        (lookupFiber @{nameEq} selected (registry before) = Just row, R247ControlPhase nameEq which before afterState tag row))
    readPhase LocalRetire (MkSystemState ambient source) afterState tag checked =
      case retireSuccessView nameEq keyEq selected ambient source tag afterState
          (checkedActionProjects nameEq keyEq (ORetire selected) (MkSystemState ambient source) afterState tag checked) of
        MkRetireSuccessView row found => (row ** (found, R247RetirePhase Refl Refl))
    readPhase LocalRemove (MkSystemState ambient source) afterState tag checked =
      case removeSuccessView nameEq keyEq selected ambient source tag afterState
          (checkedActionProjects nameEq keyEq (ORemove selected) (MkSystemState ambient source) afterState tag checked) of
        MkRemoveSuccessView row found guards childless =>
          (row ** (found, R247RemovePhase Refl (boolAndLeft _ _ guards)
            (boolAndLeft _ _ (boolAndRight _ _ guards)) childless Refl))
