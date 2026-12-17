module DGamma.R263RunTailOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R259StepTailOrigin
import DGamma.R261RunEndsAt
import DGamma.R263RunPosition
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strictly after the terminal pending root, each node uses the preserved
||| native suffix origin, including its action payload and rule tag.
public export
0 r263RunTailOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LTE (S reachedAt) at -> R239MeasuredSite request tag at (cursorTrace (rootCursor reached)) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor packet))
r263RunTailOrigin R261EndsDone past site = site
r263RunTailOrigin {packet} (R261EndsAdvanced step _ later) past site =
  r259StepTailOrigin packet step (transitive (LTESucc (r263RunPosition later)) past)
    (r263RunTailOrigin later past site)
