module DGamma.R271DecideKeysFit

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R267BundleCells
import DGamma.R267MappedCell
import DGamma.R268NativeCut
import DGamma.R271DecideKeyFitsAt
import DGamma.R271KeyFitsAt
import DGamma.R271KeyReasons
import DGamma.R271KeysFit

%default total
%unbound_implicits off

||| Decide the complete exact-selection duty. If a selected Remove is
||| crossed, a different same-key Remove cannot discharge this test.
public export
0 r271DecideKeysFit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (coreAt : Nat) -> {at, width : Nat} -> (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) -> (cells : R267BundleCells chain front readback) ->
  (keys : R271KeyReasons coreAt before afterRoot ownerRead cells) -> Dec (R271KeysFit coreAt before afterRoot ownerRead cells keys)
r271DecideKeysFit coreAt before afterRoot ownerRead R267CellsEnd _ = Yes ()
r271DecideKeysFit {chain} coreAt before afterRoot ownerRead (R267CellsBirth {reason} mapped later) (observed, others) =
  case r271DecideKeyFitsAt chain coreAt before afterRoot ownerRead (mappedHit mapped) reason observed of
    No crossed => No (\(this, _) => crossed this)
    Yes inside => case r271DecideKeysFit coreAt before afterRoot ownerRead later others of
      No crossed => No (\(_, tail) => crossed tail)
      Yes tail => Yes (inside, tail)
r271DecideKeysFit coreAt before afterRoot ownerRead (R267CellsControl _ later) keys =
  r271DecideKeysFit coreAt before afterRoot ownerRead later keys
