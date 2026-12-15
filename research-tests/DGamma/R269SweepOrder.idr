module DGamma.R269SweepOrder

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R269Sweep

%default total
%unbound_implicits off

public export
0 r269SweepOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> LTE lo hi
r269SweepOrder R269SweepDone = reflexive
r269SweepOrder (R269SweepStep _ tail) = lteSuccLeft (r269SweepOrder tail)
