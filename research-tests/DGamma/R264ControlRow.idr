module DGamma.R264ControlRow

import DGamma.Calculus
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247ControlPhase
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Retire/Remove readback for the actual pre-state row. The parent
||| role is explicit: ChildOf for the core, Root for a bundle control.
public export
record R264ControlRow
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (parent : Parent name)
  (controlled : name) {action : Action name key value world error}
  (control : O19LocalControl controlled action)
  {before, next : SystemState name key value world error} (edge : Transition before next) where
  constructor MkR264ControlRow
  controlFiber : Fiber name key value world error
  0 controlLookup : lookupFiber @{nameEq} controlled (registry before) = Just controlFiber
  0 controlParent : fiberParent controlFiber = parent
  0 controlRequest : transitionAction edge = action
  0 controlChecked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (transitionTag edge, next)
  0 controlPhase : R247ControlPhase nameEq control before next (transitionTag edge) controlFiber
