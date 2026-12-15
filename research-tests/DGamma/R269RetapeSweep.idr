module DGamma.R269RetapeSweep

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Retain the same finite history when the cursor presentation is
||| propositionally the literal sealed state/tape pair.
public export
0 r269RetapeSweep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd : SystemState name key value world error} -> {source : Transitions initial sourceEnd} ->
  {native, returned : (end : SystemState name key value world error ** Transitions initial end)} ->
  {lo, hi : Nat} -> (0 exact : native = returned) ->
  (history : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (DPair.snd native)) ->
  R269Sweep lo hi history -> R269Sweep lo hi
    (replace {p = \cap => FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      source (DPair.snd cap)} exact history)
r269RetapeSweep Refl history certified = certified
