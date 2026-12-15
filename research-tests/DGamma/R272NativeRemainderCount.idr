module DGamma.R272NativeRemainderCount

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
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
import DGamma.R269NativeReadWidth
import DGamma.R269SplitCount
import DGamma.R272ExactWalkTally
import DGamma.R272RemainingRequest

%default total
%unbound_implicits off

||| Match the request left by the checked walk to the physically read
||| owner prefix on its own terminal tape, not to an arbitrary suffix.
public export
0 r272NativeRemainderCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) ->
  (0 requestedAll : transitionCount core = width) ->
  transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))) =
    r272RemainingRequest walk
r272NativeRemainderCount walk exact =
  trans (r269NativeReadWidth (cutBack (originalOwnerSplit (r268CollectResidue walk)))
      (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
    (plusLeftCancel (r266CrossedWidth walk) (transitionCount (cutBack (originalOwnerSplit (r268CollectResidue walk))))
      (r272RemainingRequest walk) (trans (sym (r269SplitCount (originalOwnerSplit (r268CollectResidue walk))))
        (r272ExactWalkTally walk exact)))
