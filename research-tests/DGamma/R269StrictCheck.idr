module DGamma.R269StrictCheck

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R264CoreCut
import DGamma.R264FirstBundleRoot
import DGamma.R266BundleReleaseFor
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
import DGamma.R268ImageRibbon
import DGamma.R268JoinCuts
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268RibbonFromMapped
import DGamma.R268TerminalOwner
import DGamma.R269RibbonCoincides
import DGamma.R269RibbonStartsAt
import DGamma.R269SelectedReleaseCheck

%default total
%unbound_implicits off

||| Joint first-image and selected-release evidence on one strict read.
public export
0 R269StrictCheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, bound, end : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width, opened : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> {core : Transitions start bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  (walk : R266ResidualPrefix old owner (coreResidue opening) width) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} ->
  {bundle : Transitions bound end} -> (firstRoot : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  (cells : R267BundleCells chain (appendTransitions front core) (r267OpenFirstBundle firstRoot)) ->
  R266BundleReleaseFor firstRoot chain (transitionCount front) -> Type
R269StrictCheck front opening walk firstRoot cells releaseRead =
  (R269RibbonStartsAt (S (residualEndAt (r266ResidualEnd walk)) +
      transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))))
      (r268RibbonFromMapped cells),
   R269RibbonCoincides (r268JoinCuts (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))) (r268RibbonFromMapped cells),
   R269SelectedReleaseCheck front firstRoot cells
      (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))) releaseRead)
