module DGamma.R271AssessJoinedWindow

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R247InspectOwnerCore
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
import DGamma.R270OwnerImageRead
import DGamma.R271AvailableWord
import DGamma.R271DecideKeysFit
import DGamma.R271JoinGrammar
import DGamma.R271JoinedForcing
import DGamma.R271KeyReasons
import DGamma.R271KeysFit
import DGamma.R271OrderedFromWindow
import DGamma.R271ReadWindowAvailability

%default total
%unbound_implicits off

||| Assess only the native joined window. Availability is checked even
||| on a negative forcing branch. The positive branch requires the real
||| owner classifier and every original selected Remove in that core.
public export
0 r271AssessJoinedWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  {owner : name} -> {core : Transitions first boundary} -> {tape : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {front : Transitions initial start} -> {0 readback : R264BundleReadback nameEq keyEq owner core [] tape} ->
  AlignedTransitions name key world error value nameEq keyEq target ->
  (cells : R267BundleCells chain front readback) -> (phases : R267BundlePhases cells) ->
  R267LinkReport R267LedgerEmpty phases -> (coreAt : Nat) -> {at : Nat} ->
  (before : R268NativeCut target at) -> (afterRoot : R268NativeCut target (S at)) ->
  {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack afterRoot) ownerWord) ->
  (window : R270OwnerImageRead afterRoot ownerRead (r268RibbonFromMapped cells)) ->
  (keys : R271KeyReasons coreAt before afterRoot (readSplit ownerRead) cells) ->
  (R271AvailableWord nameEq keyEq (readWord (imageRead window)),
   R271JoinedForcing nameEq owner (cutFront (readSplit ownerRead)) (cutFront (readSplit (joinedRead window)))
     (R271KeysFit coreAt before afterRoot (readSplit ownerRead) cells keys))
r271AssessJoinedWindow {nameEq} {keyEq} {owner} aligned cells phases links coreAt before afterRoot ownerRead window keys =
  (r271ReadWindowAvailability aligned afterRoot ownerRead (r268RibbonFromMapped cells) window,
   classify (r247InspectOwnerCore nameEq owner (cutFront (readSplit ownerRead))) Refl)
  where
    0 classify : (observed : Maybe (ActorLifecycleCore nameEq owner (cutFront (readSplit ownerRead)))) ->
      r247InspectOwnerCore nameEq owner (cutFront (readSplit ownerRead)) = observed ->
      R271JoinedForcing nameEq owner (cutFront (readSplit ownerRead)) (cutFront (readSplit (joinedRead window)))
        (R271KeysFit coreAt before afterRoot (readSplit ownerRead) cells keys)
    classify Nothing seen = R271OwnerNotClassified seen
    classify (Just grammar) _ = case r271DecideKeysFit coreAt before afterRoot (readSplit ownerRead) cells keys of
      No crossed => R271ExactSelectionOutside grammar crossed
      Yes fits => R271NativeJoinedGrammar grammar fits
        (r271JoinGrammar afterRoot ownerRead (r268RibbonFromMapped cells) window grammar
          (r271OrderedFromWindow cells phases links coreAt before afterRoot ownerRead window keys fits))
