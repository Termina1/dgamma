module DGamma.R269WalkAdmission

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266NativeAdvance
import DGamma.R266ResidualPrefix
import DGamma.R269AdvanceAdmission

%default total
%unbound_implicits off

||| Only successful legs of the given walk need an exact seal link. A
||| refusal stays a refusal and contributes no admission obligation.
public export
0 R269WalkAdmission : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> R266ResidualPrefix old owner core width -> Type
R269WalkAdmission (R266WidthDone _) = Unit
R269WalkAdmission (R266WidthStop _ _ _ _) = Unit
R269WalkAdmission (R266WidthMove _ _ _ advance later) = (R269AdvanceAdmission advance, R269WalkAdmission later)
