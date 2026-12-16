module DGamma.R279CoreOrchestrationCell

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow

%default total
%unbound_implicits off

||| A non-lifecycle cell of the original actor core: the actual owned
||| child registration, or the actual checked child Retire/Remove row.
public export
data R279CoreOrchestrationCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {before, afterState : SystemState name key value world error} -> Transition before afterState -> Type where
  R279CoreChildBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    (child : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq child (ChildOf owner) component edge) ->
    R279CoreOrchestrationCell nameEq keyEq owner edge
  R279CoreChildControl :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
    (child : name) -> {action : Action name key value world error} -> (control : O19LocalControl child action) ->
    (0 row : R264ControlRow nameEq keyEq (ChildOf owner) child control edge) ->
    R279CoreOrchestrationCell nameEq keyEq owner edge
