module DGamma.R266CrossedWidthBound

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualPrefix
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The walk cannot cross more source cells than its requested width.
public export
0 r266CrossedWidthBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) -> LTE (r266CrossedWidth walk) width
r266CrossedWidthBound (R266WidthDone _) = LTEZero
r266CrossedWidthBound (R266WidthStop _ _ _ _) = LTEZero
r266CrossedWidthBound (R266WidthMove _ _ _ _ later) = LTESucc (r266CrossedWidthBound later)
