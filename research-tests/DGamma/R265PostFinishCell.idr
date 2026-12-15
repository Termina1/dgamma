module DGamma.R265PostFinishCell

import DGamma.Calculus
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Refined first residual core cell after a checked Finish. In the
||| lifecycle arm no Begin, Advance, Divert or Unload is possible.
public export
data R265PostFinishCell :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {before, next : SystemState name key value world error} -> Transition before next -> Type where
  R265LeaveCell :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (0 request : transitionAction edge = LLeave owner) -> R265PostFinishCell nameEq keyEq owner edge
  R265InsertCell :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (child : name) -> (component : Component key value world error) ->
    (0 row : R264RegistrationRow nameEq keyEq child (ChildOf owner) component edge) ->
    R265PostFinishCell nameEq keyEq owner edge
  R265RetireCell :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (child : name) -> (0 row : R264ControlRow nameEq keyEq (ChildOf owner) child LocalRetire edge) ->
    R265PostFinishCell nameEq keyEq owner edge
  R265RemoveCell :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    (child : name) -> (0 row : R264ControlRow nameEq keyEq (ChildOf owner) child LocalRemove edge) ->
    R265PostFinishCell nameEq keyEq owner edge
