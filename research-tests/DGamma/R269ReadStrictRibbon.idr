module DGamma.R269ReadStrictRibbon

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
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267ImageOrdinals
import DGamma.R267OpenFirstBundle
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268RibbonFromMapped
import DGamma.R268TerminalOwner
import DGamma.R269FirstRibbonAt
import DGamma.R269NativeReadWidth
import DGamma.R269OwnerBalance
import DGamma.R269RibbonStartsAt
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| On the actual terminal tape, the R268 first ribbon cell is exactly
||| at successor(pending) + native owner residue width. Local refusal may
||| make that width positive; no successful final replay is assumed.
public export
0 r269ReadStrictRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, bound, end : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width, opened : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> {core : Transitions start bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  transitionCount front + opened = S at -> (walk : R266ResidualPrefix old owner (coreResidue opening) width) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} -> {lo : Nat} ->
  R269Sweep lo (residualEndAt (r266ResidualEnd walk)) chain -> {bundle : Transitions bound end} ->
  (first : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  (cells : R267BundleCells chain (appendTransitions front core) (r267OpenFirstBundle first)) ->
  R269RibbonStartsAt (S (residualEndAt (r266ResidualEnd walk)) +
    transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))))
      (r268RibbonFromMapped cells)
r269ReadStrictRibbon front {core} opening contact walk sweep first cells =
  bindAt (r269OwnerBalance front opening contact walk)
  where
    0 bindAt : transitionCount (appendTransitions front core) = S (residualEndAt (r266ResidualEnd walk)) +
      transitionCount (cutBack (originalOwnerSplit (r268CollectResidue walk))) ->
      R269RibbonStartsAt (S (residualEndAt (r266ResidualEnd walk)) +
        transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))))
          (r268RibbonFromMapped cells)
    bindAt balance = replace {p = \slot => R269RibbonStartsAt slot (r268RibbonFromMapped cells)}
      (trans balance (cong (S (residualEndAt (r266ResidualEnd walk)) +)
        (sym (r269NativeReadWidth (cutBack (originalOwnerSplit (r268CollectResidue walk)))
          (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))))))
      (r269FirstRibbonAt sweep (appendTransitions front core)
        (replace {p = LT (residualEndAt (r266ResidualEnd walk))} (sym balance) (lteAddRight (S (residualEndAt (r266ResidualEnd walk)))))
        first cells)
