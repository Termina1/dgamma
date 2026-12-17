module DGamma.R263RunCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R260StepCount
import DGamma.R261RunEndsAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Absolute suffix bounds are based on the actual count of both tapes.
public export
0 r263RunCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached ->
  transitionCount (cursorTrace (rootCursor reached)) = transitionCount (cursorTrace (rootCursor packet))
r263RunCount R261EndsDone = Refl
r263RunCount {packet} (R261EndsAdvanced step _ later) = trans (r263RunCount later) (r260StepCount packet step)
