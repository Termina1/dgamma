module DGamma.R271KeyReasons

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R267BundleCells
import DGamma.R267MappedCell
import DGamma.R268NativeCut
import DGamma.R271KeyReasonAt

%default total
%unbound_implicits off

||| Demand exact KeyReleased observations along the actual mapped source
||| readback, not a proof assembled from labels or just the first root.
public export
0 R271KeyReasons : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) -> R267BundleCells chain front readback -> Type
R271KeyReasons coreAt before afterRoot ownerRead R267CellsEnd = Unit
R271KeyReasons {chain} coreAt before afterRoot ownerRead (R267CellsBirth {reason} mapped later) =
  (R271KeyReasonAt chain coreAt before afterRoot ownerRead (mappedHit mapped) reason,
   R271KeyReasons coreAt before afterRoot ownerRead later)
R271KeyReasons coreAt before afterRoot ownerRead (R267CellsControl _ later) =
  R271KeyReasons coreAt before afterRoot ownerRead later
