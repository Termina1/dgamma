module DGamma.R264ReadControlHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R247LocatedCheckedEquation
import DGamma.R247ReadControlPhase
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked native Retire/Remove phase at this exact head through
||| R247. The supplied grammar determines which actual row and parent.
public export
0 r264ReadControlHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {parent : Parent name} ->
  {before, next, final : SystemState name key value world error} ->
  (edge : Transition before next) -> (rest : Transitions next final) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  (controlled : name) -> {action : Action name key value world error} ->
  (control : O19LocalControl controlled action) -> transitionAction edge = action ->
  (row : Fiber name key value world error) -> lookupFiber @{nameEq} controlled (registry before) = Just row ->
  fiberParent row = parent -> R264ControlRow nameEq keyEq parent controlled control edge
r264ReadControlHead nameEq keyEq edge rest aligned controlled control request row found parent =
  MkR264ControlRow row found parent request
    (r247LocatedCheckedEquation nameEq keyEq aligned (r264LocatedHead edge rest request))
    (r247ReadControlPhase nameEq keyEq aligned controlled control (r264LocatedHead edge rest request) row found)
