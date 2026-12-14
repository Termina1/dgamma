module DGamma.R247ReadControlPhase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247CheckedRemovePhase
import DGamma.R247CheckedRetirePhase
import DGamma.R247ControlPhase
import DGamma.R247LocatedCheckedEquation
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r247ReadControlPhase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  (hit : LocatedActionOccurrence action tape) ->
  (row : Fiber name key value world error) -> lookupFiber @{nameEq} controlled (registry (actionBeforeState hit)) = Just row ->
  R247ControlPhase nameEq control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit)) row
r247ReadControlPhase nameEq keyEq aligned controlled LocalRetire hit row found =
  case r247CheckedRetirePhase nameEq keyEq controlled (actionBeforeState hit) (actionAfterState hit)
      (transitionTag (locatedTransition hit)) row found (r247LocatedCheckedEquation nameEq keyEq aligned hit) of
    (tag, result) => R247RetirePhase tag result
r247ReadControlPhase nameEq keyEq aligned controlled LocalRemove hit row found =
  case r247CheckedRemovePhase nameEq keyEq controlled (actionBeforeState hit) (actionAfterState hit)
      (transitionTag (locatedTransition hit)) row found (r247LocatedCheckedEquation nameEq keyEq aligned hit) of
    (tag, retired, inactive, childless, result) => R247RemovePhase tag retired inactive childless result
