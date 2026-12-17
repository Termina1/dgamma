module DGamma.R270ReadAlignedWindowPhases

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264BundleReadback
import DGamma.R267BirthLedger
import DGamma.R267BundleCells
import DGamma.R267BundlePhases
import DGamma.R267ImageOrdinals
import DGamma.R267LinkReport
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonFromMapped
import DGamma.R268RibbonWord
import DGamma.R270AlignedImageWindow
import DGamma.R270LocalizeWindowLinks
import DGamma.R270NativePhases
import DGamma.R270OwnerImageRead
import DGamma.R270ReadNativePhases
import DGamma.R270WindowLinks

%default total
%unbound_implicits off

||| Read every control phase at the very local occurrence selected by the
||| empty-ledger window provenance, using the existing target alignment.
public export
0 r270ReadAlignedWindowPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core [] tape} ->
  (cells : R267BundleCells chain front readback) -> (phases : R267BundlePhases cells) ->
  (links : R267LinkReport R267LedgerEmpty phases) -> AlignedTransitions name key world error value nameEq keyEq target ->
  {at : Nat} -> (outer : R268NativeCut target at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) ->
  (window : R270OwnerImageRead outer ownerRead (r268RibbonFromMapped cells)) ->
  R270NativePhases (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead)))
    (cutFront (readSplit (imageRead window))) R267LedgerEmpty phases
    (r270LocalizeWindowLinks cells phases links outer ownerRead window)
r270ReadAlignedWindowPhases cells phases links aligned outer ownerRead window =
  r270ReadNativePhases (appendTransitions (cutFront outer) (cutFront (readSplit ownerRead)))
    (cutFront (readSplit (imageRead window))) R267LedgerEmpty phases
    (r270AlignedImageWindow aligned outer ownerRead window)
    (r270LocalizeWindowLinks cells phases links outer ownerRead window)
