module DGamma.R266PrefixTally

import DGamma.Calculus
import DGamma.CP3
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualPrefix
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Report a strict shortfall exactly in the branch ending at a local
||| refusal. Otherwise the entire requested width was crossed.
public export
0 r266PrefixTally : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) ->
  Either (LT (r266CrossedWidth walk) width) (r266CrossedWidth walk = width)
r266PrefixTally (R266WidthDone _) = Right Refl
r266PrefixTally (R266WidthStop _ _ _ _) = Left (LTESucc LTEZero)
r266PrefixTally (R266WidthMove _ _ _ _ later) = case r266PrefixTally later of
  Left short => Left (LTESucc short)
  Right through => Right (cong S through)
