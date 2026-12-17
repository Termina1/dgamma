module DGamma.R267ImageOrdinals

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R267BundleCells
import DGamma.R267MappedCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Read target coordinates in SOURCE cell order. Sorting would conceal
||| an inversion, and filtering would conceal a gap between chosen cells.
public export
0 r267ImageOrdinals :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  R267BundleCells chain front readback -> List Nat
r267ImageOrdinals R267CellsEnd = []
r267ImageOrdinals (R267CellsBirth mapped tail) = locatedActionOrdinal (mappedHit mapped) :: r267ImageOrdinals tail
r267ImageOrdinals (R267CellsControl mapped tail) = locatedActionOrdinal (mappedHit mapped) :: r267ImageOrdinals tail
