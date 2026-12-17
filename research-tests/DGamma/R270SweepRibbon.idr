module DGamma.R270SweepRibbon

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R264BundleReadback
import DGamma.R264LocatedHead
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R268ImageRibbon
import DGamma.R268RibbonFromMapped
import DGamma.R269FrontMappedImage
import DGamma.R269Sweep
import DGamma.R270PrependCoverage
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Follow the original pointed roster. Both births and controls are
||| beyond the sweep, and every source step extends the literal front.
public export
0 r270SweepRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {prior : List name} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> (front : Transitions initial start) -> LT hi (transitionCount front) ->
  {0 readback : R264BundleReadback nameEq keyEq owner core prior tape} ->
  (cells : R267BundleCells chain front readback) ->
  R270RibbonCoverage (transitionCount front) (r268RibbonFromMapped cells)
r270SweepRibbon _ _ _ R267CellsEnd = ()
r270SweepRibbon {hi} sweep front past (R267CellsBirth {edge} head tail) =
  r270PrependCoverage (MkR239MeasuredSite (mappedHit head) Refl (mappedTag head)) (r268RibbonFromMapped tail)
    (r269FrontMappedImage sweep front past head)
    (replace {p = \slot => R270RibbonCoverage slot (r268RibbonFromMapped tail)} (transitionPrefixLength front edge)
      (r270SweepRibbon sweep (appendTransitions front (MoreTransitions edge NoTransitions))
        (replace {p = LT hi} (sym (transitionPrefixLength front edge)) (lteSuccRight past)) tail))
r270SweepRibbon {hi} sweep front past (R267CellsControl {edge} head tail) =
  r270PrependCoverage (MkR239MeasuredSite (mappedHit head) Refl (mappedTag head)) (r268RibbonFromMapped tail)
    (r269FrontMappedImage sweep front past head)
    (replace {p = \slot => R270RibbonCoverage slot (r268RibbonFromMapped tail)} (transitionPrefixLength front edge)
      (r270SweepRibbon sweep (appendTransitions front (MoreTransitions edge NoTransitions))
        (replace {p = LT hi} (sym (transitionPrefixLength front edge)) (lteSuccRight past)) tail))
