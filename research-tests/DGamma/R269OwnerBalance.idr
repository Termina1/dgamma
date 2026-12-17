module DGamma.R269OwnerBalance

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R258RootCursor
import DGamma.R264CoreCut
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R266TerminalPosition
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R269SplitCount

%default total
%unbound_implicits off

||| Account for every original core cell: accepted opening prefix,
||| successful mixed crossings, and surviving native owner residue.
public export
0 r269OwnerBalance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width, opened : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> {core : Transitions start bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  transitionCount front + opened = S at -> (walk : R266ResidualPrefix old owner (coreResidue opening) width) ->
  transitionCount (appendTransitions front core) = S (residualEndAt (r266ResidualEnd walk)) +
    transitionCount (cutBack (originalOwnerSplit (r268CollectResidue walk)))
r269OwnerBalance {at} {opened} front {core} opening contact walk =
  trans (o19TransitionCountAppend front core)
    (trans (cong (\bodyWidth => transitionCount front + bodyWidth)
        (r269SplitCount (MkR268NativeCut (innerState opening) (coreConsumed opening) (coreResidue opening)
          (coreConsumedWidth opening) (coreCutExact opening))))
      (trans (plusAssociative (transitionCount front) opened (transitionCount (coreResidue opening)))
        (trans (cong (\prefixWidth => prefixWidth + transitionCount (coreResidue opening)) contact)
          (finish (transitionCount (cutBack (originalOwnerSplit (r268CollectResidue walk))))
            (r269SplitCount (originalOwnerSplit (r268CollectResidue walk)))))))
  where
    0 finish : (leftover : Nat) -> transitionCount (coreResidue opening) = r266CrossedWidth walk + leftover ->
      S at + transitionCount (coreResidue opening) = S (residualEndAt (r266ResidualEnd walk)) + leftover
    finish leftover decomposes = trans (cong (S at +) decomposes)
      (trans (plusAssociative (S at) (r266CrossedWidth walk) leftover)
        (cong (\prefixWidth => S prefixWidth + leftover) (sym (r266TerminalPosition walk))))
