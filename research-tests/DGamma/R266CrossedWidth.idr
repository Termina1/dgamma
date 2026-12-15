module DGamma.R266CrossedWidth

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R266ResidualPrefix
import Decidable.Equality

%default total
%unbound_implicits off

||| Only successful native nodes contribute to the crossed width.
public export
0 r266CrossedWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> R266ResidualPrefix old owner core width -> Nat
r266CrossedWidth (R266WidthDone _) = Z
r266CrossedWidth (R266WidthStop _ _ _ _) = Z
r266CrossedWidth (R266WidthMove _ _ _ _ later) = S (r266CrossedWidth later)
