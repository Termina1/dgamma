module DGamma.R263RunFinalRow

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R261RunEndsAt
import DGamma.R263StepFinalRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose each actual node's terminal row all the way to Done, rather
||| than infer endpoint support from the absence of exterior lifecycle.
public export
0 r263RunFinalRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> (owner : name) -> FiberControlMaybeRelated
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor packet))))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor reached))))
r263RunFinalRow {name} {key} {world} {error} {value} {nameEq} {packet} R261EndsDone owner =
  fiberControlMaybeReflexive (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor packet))))
r263RunFinalRow {packet} (R261EndsAdvanced step _ later) owner =
  fiberControlMaybeTransitive (r263StepFinalRow packet step owner) (r263RunFinalRow later owner)
