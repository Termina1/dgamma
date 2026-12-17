module DGamma.R279BundleOrchestrationCell

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow

%default total
%unbound_implicits off

||| A root cell inside the ordered attachment, with its source checked row
||| and the local forcing reason or the earlier root at the actual roster.
public export
data R279BundleOrchestrationCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {coreStart, coreEnd, before, afterState : SystemState name key value world error} ->
  Transitions coreStart coreEnd -> Transition before afterState -> Type where
  R279BundleRootBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {coreStart, coreEnd, before, afterState : SystemState name key value world error} ->
    {core : Transitions coreStart coreEnd} -> {edge : Transition before afterState} ->
    (prior : List name) -> (root : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq root Root component edge) ->
    (0 reason : AttachedReason nameEq owner core prior component) ->
    R279BundleOrchestrationCell nameEq keyEq owner core edge
  R279BundleRootControl :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {coreStart, coreEnd, before, afterState : SystemState name key value world error} ->
    {core : Transitions coreStart coreEnd} -> {edge : Transition before afterState} ->
    (prior : List name) -> (root : name) -> {action : Action name key value world error} -> (control : O19LocalControl root action) ->
    (0 member : Elem root prior) -> (0 row : R264ControlRow nameEq keyEq Root root control edge) ->
    R279BundleOrchestrationCell nameEq keyEq owner core edge
