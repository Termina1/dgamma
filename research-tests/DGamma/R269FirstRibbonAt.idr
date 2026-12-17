module DGamma.R269FirstRibbonAt

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R264FirstBundleRoot
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267MappedCell
import DGamma.R267OpenFirstBundle
import DGamma.R268ImageRibbon
import DGamma.R268RibbonFromMapped
import DGamma.R269FrontMappedImage
import DGamma.R269RibbonStartsAt
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Consume the first released-key birth of this R264 readback and the
||| exact R267 mapped cells that R268 uses. No target-label selection.
public export
0 r269FirstRibbonAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {bundle : Transitions boundary end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {lo, hi : Nat} -> R269Sweep lo hi chain -> (front : Transitions initial boundary) -> LT hi (transitionCount front) ->
  (firstRoot : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  (cells : R267BundleCells chain front (r267OpenFirstBundle firstRoot)) ->
  R269RibbonStartsAt (transitionCount front) (r268RibbonFromMapped cells)
r269FirstRibbonAt _ _ _ R264NoBundleRoot R267CellsEnd = ()
r269FirstRibbonAt sweep front outside (R264FirstBundleRead _ _ _ _ _ _) (R267CellsBirth hit _) =
  r269FrontMappedImage sweep front outside hit
