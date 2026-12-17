module DGamma.R246ThirdNativePrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R236NativeTape
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import Decidable.Equality

%default total
%unbound_implicits off

||| The third native tape retains the exact earlier frame and pre-terminal
||| core, including every indexed edge object and its before-state. The
||| terminal itself is outside this prefix and receives no such guarantee.
public export
0 r246ThirdNativePrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  {segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached} ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  r236TakeNative (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node))))
    (swappedTrace (terminalResult node)) =
  (ownerTerminalBefore (terminalBoundary node) ** appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
r246ThirdNativePrefix {earlier} node =
  trans (cong (r236TakeNative (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))))
      (swappedDecomposition (terminalResult node)))
    (r236NativeTakenAppend (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
      (MoreTransitions (movedRight (terminalDiamond node))
        (MoreTransitions (movedLeft (terminalDiamond node)) (replayedSuffix (terminalResult node)))))
