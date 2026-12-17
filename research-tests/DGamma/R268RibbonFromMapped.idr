module DGamma.R268RibbonFromMapped

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R268ImageRibbon

%default total
%unbound_implicits off

||| Use the mapped hits themselves, with their original typed actions
||| and rule equalities. No occurrence is searched for a second time.
public export
0 r268RibbonFromMapped : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (cells : R267BundleCells chain front readback) -> R268ImageRibbon target (r267ImageOrdinals cells)
r268RibbonFromMapped R267CellsEnd = R268ImagesEnd
r268RibbonFromMapped (R267CellsBirth head tail) =
  R268ImageThen (MkR239MeasuredSite (mappedHit head) Refl (mappedTag head)) (r268RibbonFromMapped tail)
r268RibbonFromMapped (R267CellsControl head tail) =
  R268ImageThen (MkR239MeasuredSite (mappedHit head) Refl (mappedTag head)) (r268RibbonFromMapped tail)
