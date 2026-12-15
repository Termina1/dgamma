module DGamma.R271KeysFit

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R267BundleCells
import DGamma.R267MappedCell
import DGamma.R268NativeCut
import DGamma.R271KeyFitsAt
import DGamma.R271KeyReasons

%default total
%unbound_implicits off

||| All and only the recorded reason selections are required to fit the
||| same owner residue. The source reason list may not be replaced.
public export
0 R271KeysFit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) -> (cells : R267BundleCells chain front readback) ->
  R271KeyReasons coreAt before afterRoot ownerRead cells -> Type
R271KeysFit coreAt before afterRoot ownerRead R267CellsEnd _ = Unit
R271KeysFit {chain} coreAt before afterRoot ownerRead (R267CellsBirth {reason} mapped later) (observed, others) =
  (R271KeyFitsAt chain coreAt before afterRoot ownerRead (mappedHit mapped) reason observed,
   R271KeysFit coreAt before afterRoot ownerRead later others)
R271KeysFit coreAt before afterRoot ownerRead (R267CellsControl _ later) keys =
  R271KeysFit coreAt before afterRoot ownerRead later keys
