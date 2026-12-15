module DGamma.R265PairPermit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R264ControlRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Side conditions for a single root/child orchestration crossing.
||| The head is on the current tape; early evidence is on the pre-root cut.
public export
data R265PairPermit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (first : SystemState name key value world error) ->
  {middle, last : SystemState name key value world error} -> Transition middle last -> Type where
  R265PermitInsert :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (child : name) -> (payload : Component key value world error) ->
    (0 request : transitionAction right = OInsert child (ChildOf owner) payload) ->
    (0 distinct : Not (transitionActor right = root)) -> (0 foreignChild : Not (child = root)) ->
    (0 foreignLicensor : Not (owner = root)) ->
    (0 early : CheckedEarlyApplication name key world error value nameEq keyEq first
      (transitionAction right) (transitionTag right)) -> R265PairPermit nameEq keyEq root owner first right
  R265PermitControl :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
    {first, middle, last : SystemState name key value world error} -> {right : Transition middle last} ->
    (child : name) -> {action : Action name key value world error} -> (control : O19LocalControl child action) ->
    (0 row : R264ControlRow nameEq keyEq (ChildOf owner) child control right) ->
    (0 distinct : Not (transitionActor right = root)) ->
    (0 earlier : lookupFiber @{nameEq} {name} {key} {value} {world} {error} child (registry first) = Just (controlFiber row)) ->
    (0 early : CheckedEarlyApplication name key world error value nameEq keyEq first
      (transitionAction right) (transitionTag right)) -> R265PairPermit nameEq keyEq root owner first right
