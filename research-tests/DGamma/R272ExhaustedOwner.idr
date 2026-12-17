module DGamma.R272ExhaustedOwner

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R262NativeWord
import DGamma.R264CoreCut
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268TerminalOwner
import DGamma.R272NativeRemainderCount
import DGamma.R272NativeZeroWord
import DGamma.R272RemainingRequest

%default total
%unbound_implicits off

||| Use the exact core and request of the strict R266ContinuationFor
||| branch. Only a terminal Done makes the remaining request zero.
public export
0 r272ExhaustedOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, first, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, opened : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at) ->
  {core : Transitions first bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  (walk : R266ResidualPrefix old owner (coreResidue opening) (transitionCount (coreResidue opening))) ->
  (0 done : r272RemainingRequest walk = Z) ->
  R262NativeWord (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))) []
r272ExhaustedOwner old opening walk exhausted =
  r272NativeZeroWord (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))))
    (trans (r272NativeRemainderCount walk Refl) exhausted)
