module DGamma.R271ReadStrictWindowKeys

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R264CoreCut
import DGamma.R264FirstBundleRoot
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267OpenFirstBundle
import DGamma.R268AfterMeasured
import DGamma.R268BeforeMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268RibbonFromMapped
import DGamma.R268TerminalOwner
import DGamma.R269ReadStrictRelease
import DGamma.R269Sweep
import DGamma.R270OwnerImageRead
import DGamma.R270RibbonCoverage
import DGamma.R271KeyReasons
import DGamma.R271ReadKeyReasons
import DGamma.R271ReadKeyReleaseAt
import DGamma.R271ReadRibbonSlots
import DGamma.R271RibbonSlots

%default total
%unbound_implicits off

||| Apply strict-release partitioning to each source-selected Remove on
||| the exact admitted sweep, using the actual joined window's slots.
public export
0 r271ReadStrictWindowKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, bound, end : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width, opened : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> (core : Transitions start bound) -> (back : Transitions bound sourceEnd) ->
  appendTransitions front (appendTransitions core back) = fromTape ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq fromTape ->
  UniqueRawNameInsertions name key world error value nameEq keyEq fromTape ->
  (opening : R264CoreCut nameEq owner core opened) -> transitionCount front + opened = S at ->
  (walk : R266ResidualPrefix old owner (coreResidue opening) width) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} -> {lo : Nat} ->
  R269Sweep lo (residualEndAt (r266ResidualEnd walk)) chain -> transitionCount front = S (S lo) ->
  {bundle : Transitions bound end} -> (firstRoot : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  (cells : R267BundleCells chain (appendTransitions front core) (r267OpenFirstBundle firstRoot)) ->
  R270OwnerImageRead (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)) (r268RibbonFromMapped cells) ->
  R271KeyReasons (transitionCount front) (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))) cells
r271ReadStrictWindowKeys front core back split sourceBundle sourceUnique opening contact walk {chain} sweep startAt firstRoot cells window =
  r271ReadKeyReasons (transitionCount front) (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
    (\release, birth, lower => r271ReadKeyReleaseAt chain front core back split sourceBundle
      (cursorBundle (rootCursor (terminalRoot (r266ResidualEnd walk)))) sourceUnique
      (cursorUnique (rootCursor (terminalRoot (r266ResidualEnd walk)))) release
      (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
      (r269ReadStrictRelease front opening contact walk sweep startAt) birth lower) cells
    (S (residualEndAt (r266ResidualEnd walk)) +
      transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))))) reflexive
    (r271ReadRibbonSlots _ (r268RibbonFromMapped cells) (exactCoverage window))
