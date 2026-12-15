module DGamma.R265MovedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R264ControlRow
import DGamma.R264ReadControlHead
import DGamma.R265SealedStep
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked Retire or Remove phase on the actual moved-right
||| edge. Its already authenticated early row carries the ChildOf role.
||| This does not select a released key or identify a bundled root.
public export
0 r265MovedControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  {view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request} ->
  (node : R265SealedStep packet view) ->
  (child : name) -> {action : Action name key value world error} -> (control : O19LocalControl child action) ->
  (row : R264ControlRow nameEq keyEq (ChildOf owner) child control (suffixHead view)) ->
  lookupFiber @{nameEq} {name} {key} {value} {world} {error} child
    (registry (actionBeforeState (actualOccurrence (rootSite packet)))) = Just (controlFiber row) ->
  R264ControlRow nameEq keyEq (ChildOf owner) child control (movedRight (sealedDiamond node))
r265MovedControl {nameEq} {keyEq} packet node child control row earlier =
  r264ReadControlHead nameEq keyEq (movedRight (sealedDiamond node))
    (MoreTransitions (movedLeft (sealedDiamond node)) NoTransitions) (movedPairAligned (sealedDiamond node))
    child control (trans (movedRightAction (sealedDiamond node)) (controlRequest row)) (controlFiber row) earlier (controlParent row)
