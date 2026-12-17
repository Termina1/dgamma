module DGamma.R264CoreCell

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Native readback indexed by one actual core edge. Lifecycle ownership
||| is distinct from the ChildOf role of orchestration rows.
public export
data R264CoreCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {before, next : SystemState name key value world error} -> Transition before next -> Type where
  R264CoreLife :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (0 lifecycle : isLifecycleAction (transitionAction edge) = True) -> (0 owned : transitionActor edge = owner) ->
    R264CoreCell nameEq keyEq owner edge
  R264CoreChildRegistration :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (child : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq child (ChildOf owner) component edge) ->
    R264CoreCell nameEq keyEq owner edge
  R264CoreChildControl :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (child : name) -> {action : Action name key value world error} ->
    (control : O19LocalControl child action) ->
    (0 row : R264ControlRow nameEq keyEq (ChildOf owner) child control edge) -> R264CoreCell nameEq keyEq owner edge
