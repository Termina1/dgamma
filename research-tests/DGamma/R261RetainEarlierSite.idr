module DGamma.R261RetainEarlierSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259StepRefusal
import DGamma.R261RunEndsAt
import DGamma.R261StepPrefixTarget
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a previously moved cell across the remaining actual advances.
||| The strict prefix bound grows with the pending root, not with a guessed
||| list of later cut positions.
public export
0 r261RetainEarlierSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LT at position -> R239MeasuredSite request tag at (cursorTrace (rootCursor packet)) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor reached))
r261RetainEarlierSite R261EndsDone earlier site = site
r261RetainEarlierSite {packet} (R261EndsAdvanced step _ later) earlier site =
  r261RetainEarlierSite later (lteSuccRight earlier) (r261StepPrefixTarget packet step earlier site)
