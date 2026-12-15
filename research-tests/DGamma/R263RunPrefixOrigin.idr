module DGamma.R263RunPrefixOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R261RunEndsAt
import DGamma.R261StepPrefixOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the preserved request and rule back across every actual node.
||| Strictly before the initial root, every origin is an untouched prefix.
public export
0 r263RunPrefixOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LT at position -> R239MeasuredSite request tag at (cursorTrace (rootCursor reached)) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor packet))
r263RunPrefixOrigin R261EndsDone earlier site = site
r263RunPrefixOrigin {packet} (R261EndsAdvanced step _ later) earlier site =
  r261StepPrefixOrigin packet step earlier (r263RunPrefixOrigin later (lteSuccRight earlier) site)
