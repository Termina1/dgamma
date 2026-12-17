module DGamma.R263RunPosition

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R261RunEndsAt
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every admitted node advances the same pending root by one position.
public export
0 r263RunPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> LTE position reachedAt
r263RunPosition R261EndsDone = reflexive
r263RunPosition (R261EndsAdvanced _ _ later) = lteSuccLeft (r263RunPosition later)
