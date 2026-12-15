module DGamma.R271OrderedFromWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R236NativeTape
import DGamma.R262NativeWord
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
import DGamma.R270LocalizeWindowLinks
import DGamma.R270OwnerImageRead
import DGamma.R270RibbonCoverage
import DGamma.R270WindowLinks
import DGamma.R271BuildOrderedImage
import DGamma.R271EarlierReasons
import DGamma.R271ImageSplit
import DGamma.R271KeyReasons
import DGamma.R271KeysFit
import DGamma.R271ReadRibbonSlots
import DGamma.R271ReadWindowEarlierReasons
import DGamma.R271RibbonSlots

%default total
%unbound_implicits off

||| Produce the native target ordered grammar from the actual R270 join
||| and the *positive exact-selection duty*. This proves neither that the
||| owner residue itself is an owner core nor canonical placement.
public export
0 r271OrderedFromWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core [] tape} ->
  (cells : R267BundleCells chain front readback) -> (phases : R267BundlePhases cells) ->
  R267LinkReport R267LedgerEmpty phases -> (coreAt : Nat) -> {at : Nat} ->
  (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack afterRoot) ownerWord) ->
  (window : R270OwnerImageRead afterRoot ownerRead (r268RibbonFromMapped cells)) ->
  (keys : R271KeyReasons coreAt before afterRoot (readSplit ownerRead) cells) ->
  R271KeysFit coreAt before afterRoot (readSplit ownerRead) cells keys ->
  OrderedForcedRootBundle nameEq owner (cutFront (readSplit ownerRead)) [] (cutFront (readSplit (imageRead window)))
r271OrderedFromWindow cells phases links coreAt {at} before afterRoot ownerRead window keys fits =
  r271BuildOrderedImage coreAt before afterRoot (readSplit ownerRead)
    (appendTransitions (cutFront afterRoot) (cutFront (readSplit ownerRead))) (cutFront (readSplit (imageRead window)))
    (appendTransitions (cutFront afterRoot) (cutFront (readSplit ownerRead))) (cutBack (readSplit (imageRead window)))
    (r271ImageSplit afterRoot ownerRead (r268RibbonFromMapped cells) window) R267LedgerEmpty phases
    (replace {p = \index => R271RibbonSlots index (r268RibbonFromMapped cells)}
      (sym (trans (r236NativeAppendCount (cutFront afterRoot) (cutFront (readSplit ownerRead)))
        (cong (+ transitionCount (cutFront (readSplit ownerRead))) (cutWidth afterRoot))))
      (r271ReadRibbonSlots (S at + transitionCount (cutFront (readSplit ownerRead))) (r268RibbonFromMapped cells) (exactCoverage window)))
    (r270LocalizeWindowLinks cells phases links afterRoot ownerRead window)
    (r271ReadWindowEarlierReasons cells phases links afterRoot ownerRead window) keys fits (readWord (imageRead window))
