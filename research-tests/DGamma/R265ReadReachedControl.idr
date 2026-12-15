module DGamma.R265ReadReachedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247LocatedCheckedEquation
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264ReadControlHead
import DGamma.R265ChildParent
import DGamma.R265ControlPresent
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual reached Retire/Remove pre-row. A different parent
||| is a local typed refusal; a match gets the full checked control phase.
public export
0 r265ReadReachedControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (child, owner : name) ->
  {before, next, final : SystemState name key value world error} ->
  (edge : Transition before next) -> (rest : Transitions next final) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  {action : Action name key value world error} -> (control : O19LocalControl child action) ->
  transitionAction edge = action ->
  Either (row : Fiber name key value world error **
    (lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry before) = Just row,
     Not (fiberParent row = ChildOf owner)))
    (R264ControlRow nameEq keyEq (ChildOf owner) child control edge)
r265ReadReachedControl nameEq keyEq child owner {before} {next} edge rest aligned control request =
  case r265ControlPresent nameEq keyEq child control before next (transitionTag edge)
    (r247LocatedCheckedEquation nameEq keyEq aligned (r264LocatedHead edge rest request)) of
    (row ** found) => case r265ChildParent nameEq (fiberParent row) owner of
      No other => Left (row ** (found, other))
      Yes parent => Right (r264ReadControlHead nameEq keyEq edge rest aligned child control request row found parent)
