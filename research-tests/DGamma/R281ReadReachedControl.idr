module DGamma.R281ReadReachedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R264ControlRow
import DGamma.R265ChildParent
import DGamma.R265ControlPresent
import Decidable.Equality

%default total
%unbound_implicits off

||| Re-invert the checked Retire/Remove at its actual reached cut. The
||| prescribed parent is checked against the row found there, never against
||| an original row. A mismatched native parent has a typed refusal.
public export
0 r281ReadReachedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (controlled : name) -> (expected : Parent name) ->
  {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  (hit : LocatedActionOccurrence action tape) ->
  Either (row : Fiber name key value world error **
    (lookupFiber @{nameEq} controlled (registry (actionBeforeState hit)) = Just row,
     Not (fiberParent row = expected)))
    (R264ControlRow nameEq keyEq expected controlled control (locatedTransition hit))
r281ReadReachedControl {name} nameEq keyEq aligned controlled expected control hit =
  case r265ControlPresent nameEq keyEq controlled control (actionBeforeState hit) (actionAfterState hit)
    (transitionTag (locatedTransition hit)) checked of
      (row ** found) => case role (fiberParent row) expected of
        No other => Left (row ** (found, other))
        Yes actual => Right (MkR264ControlRow row found actual (locatedAction hit) checked
          (r247ReadControlPhase nameEq keyEq aligned controlled control hit row found))
  where
    0 checked : checkedApplyAction @{nameEq} @{keyEq} action (actionBeforeState hit) =
      Just (transitionTag (locatedTransition hit), actionAfterState hit)
    checked = r247LocatedCheckedEquation nameEq keyEq aligned hit

    0 role : (actual, prescribed : Parent name) -> Dec (actual = prescribed)
    role Root Root = Yes Refl
    role (ChildOf recorded) Root = No (\same => case same of Refl impossible)
    role actual (ChildOf owner) = r265ChildParent nameEq actual owner
