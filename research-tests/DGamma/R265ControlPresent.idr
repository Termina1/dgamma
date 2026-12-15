module DGamma.R265ControlPresent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5O19ExpandedControlReplaySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Retire and Remove each require an actual row at their own
||| source cut. No earlier source row is reused on the reached tape.
public export
0 r265ControlPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (child : name) -> {action : Action name key value world error} ->
  O19LocalControl child action -> (before, next : SystemState name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, next) ->
  (row : Fiber name key value world error **
    lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry before) = Just row)
r265ControlPresent nameEq keyEq child LocalRetire (MkSystemState ambient rows) next tag checked =
  case retireSuccessView nameEq keyEq child ambient rows tag next
    (checkedActionProjects nameEq keyEq (ORetire child) (MkSystemState ambient rows) next tag checked) of
    MkRetireSuccessView row found => (row ** found)
r265ControlPresent nameEq keyEq child LocalRemove (MkSystemState ambient rows) next tag checked =
  case removeSuccessView nameEq keyEq child ambient rows tag next
    (checkedActionProjects nameEq keyEq (ORemove child) (MkSystemState ambient rows) next tag checked) of
    MkRemoveSuccessView row found _ _ => (row ** found)
