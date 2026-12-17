module DGamma.R265RunTailTarget

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R260StepTailTarget
import DGamma.R261RunEndsAt
import DGamma.R263RunPosition
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a source site strictly past the eventual pending root through
||| every genuine replay. Each seal preserves this absolute ordinal and
||| both labels; neither a target row nor a target prefix is invented.
public export
0 r265RunTailTarget : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  LTE (S reachedAt) at -> R239MeasuredSite request tag at (cursorTrace (rootCursor packet)) ->
  R239MeasuredSite request tag at (cursorTrace (rootCursor reached))
r265RunTailTarget R261EndsDone past site = site
r265RunTailTarget {packet} (R261EndsAdvanced step _ later) past site =
  r265RunTailTarget later past
    (r260StepTailTarget packet step (transitive (LTESucc (r263RunPosition later)) past) site)
