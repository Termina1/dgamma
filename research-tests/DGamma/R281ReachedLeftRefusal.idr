module DGamma.R281ReachedLeftRefusal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Refusals of the restricted left control branch on the reached edge.
||| A birth remains an actual checked insertion, not authority to move it.
||| A parent mismatch names the row at this cut, not any original row.
public export
data R281ReachedLeftRefusal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, next : SystemState name key value world error} -> Transition before next -> Type where
  R281ReachedLeftBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (registered : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq registered parent component edge) ->
    R281ReachedLeftRefusal nameEq keyEq edge
  R281ReachedLeftWrongParent :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
    (expected : Parent name) -> (0 request : transitionAction edge = action) ->
    (row : Fiber name key value world error) ->
    (0 found : lookupFiber @{nameEq} controlled (registry before) = Just row) ->
    (0 other : Not (fiberParent row = expected)) ->
    R281ReachedLeftRefusal nameEq keyEq edge
