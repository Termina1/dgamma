module DGamma.R269AppendSweep

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Compose sweeps only at the identical reached tape and pending cut.
public export
0 r269AppendSweep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, middleEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {middle : Transitions initial middleEnd} ->
  {target : Transitions initial targetEnd} ->
  {first : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source middle} ->
  {second : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq middle target} ->
  {lo, between, hi : Nat} -> R269Sweep lo between first -> R269Sweep between hi second ->
  R269Sweep lo hi (o19AppendFinite first second)
r269AppendSweep R269SweepDone second = second
r269AppendSweep (R269SweepStep exact rest) second = R269SweepStep exact (r269AppendSweep rest second)
