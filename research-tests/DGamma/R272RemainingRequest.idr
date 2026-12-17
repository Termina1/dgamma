module DGamma.R272RemainingRequest

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R266ResidualPrefix

%default total
%unbound_implicits off

||| Read the request at the actual last node. A refusal retains its
||| positive request; a Done retains zero, regardless of its raw core.
public export
0 r272RemainingRequest : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> R266ResidualPrefix old owner core width -> Nat
r272RemainingRequest (R266WidthDone _) = Z
r272RemainingRequest (R266WidthStop {width = rest} _ _ _ _) = S rest
r272RemainingRequest (R266WidthMove _ _ _ _ later) = r272RemainingRequest later
