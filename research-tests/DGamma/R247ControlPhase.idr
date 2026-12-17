module DGamma.R247ControlPhase

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19ExpandedControlReplaySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Native phase for the observed row at this cut, with the exact next
||| state. The Retire branch does not claim pre-inactivity; only Remove
||| proves the actual retired/inactive/childless guard.
public export
data R247ControlPhase :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {controlled : name} -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> (before, afterState : SystemState name key value world error) ->
  RuleTag -> Fiber name key value world error -> Type where
  R247RetirePhase :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {controlled : name} -> {tag : RuleTag} ->
    {row : Fiber name key value world error} -> {before, afterState : SystemState name key value world error} ->
    tag = ORetireTag ->
    afterState = MkSystemState (worldState before) (replaceBinding @{nameEq} controlled (retireFiber row) (registry before)) ->
    R247ControlPhase nameEq {controlled} LocalRetire before afterState tag row
  R247RemovePhase :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {controlled : name} -> {tag : RuleTag} ->
    {row : Fiber name key value world error} -> {before, afterState : SystemState name key value world error} ->
    tag = ORemoveTag -> retired row = True -> isInactive (fiberLifecycle row) = True ->
    hasChild @{nameEq} {name} {key} {value} {world} {error} controlled (registry before) = False ->
    afterState = MkSystemState (worldState before) (deleteBinding @{nameEq} controlled (registry before)) ->
    R247ControlPhase nameEq {controlled} LocalRemove before afterState tag row
