module DGamma.R267MapBundleCells

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R264ControlRow
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267AdvanceBundleSplit
import DGamma.R267BundleCells
import DGamma.R267MapCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow each pointed original cell while advancing the literal source
||| split. Passing a control does not alter the original sequence of births.
public export
0 r267MapBundleCells :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (front : Transitions initial start) -> (outside : Transitions end sourceEnd) ->
  appendTransitions front (appendTransitions tape outside) = source ->
  (readback : R264BundleReadback nameEq keyEq owner core prior tape) -> R267BundleCells chain front readback
r267MapBundleCells source chain front outside split R264BundleDone = R267CellsEnd
r267MapBundleCells source chain front outside split (R264BundleBirth {edge} {rest} _ _ row _ later) =
  R267CellsBirth
    (r267MapCell source front (MoreTransitions edge rest) outside split chain (r264LocatedHead edge rest (registrationRequest row)))
    (r267MapBundleCells source chain (appendTransitions front (MoreTransitions edge NoTransitions)) outside
      (r267AdvanceBundleSplit front edge rest outside split) later)
r267MapBundleCells source chain front outside split (R264BundleControl {edge} {rest} _ _ _ row later) =
  R267CellsControl
    (r267MapCell source front (MoreTransitions edge rest) outside split chain (r264LocatedHead edge rest (controlRequest row)))
    (r267MapBundleCells source chain (appendTransitions front (MoreTransitions edge NoTransitions)) outside
      (r267AdvanceBundleSplit front edge rest outside split) later)
