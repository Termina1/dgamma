module DGamma.R246ThirdContinuation

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R236NativeTape
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R244ThirdSuffixWord
import DGamma.R246ReachedContinuation
import DGamma.R246TwoRequestCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the exact third returned tape after its real moved Begin and
||| terminal and the sealed Finish and root cells. This is the native
||| continuation, not another tape with the same word.
public export
0 r246ThirdContinuation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  R246ReachedContinuation name key world error value (swappedTrace (terminalResult node))
    (S (S (S (transitionCount (appendTransitions earlier core))))) (macroNativeWord originalTail)
r246ThirdContinuation {earlier} {originalTail} {actor} {root} {component} segments node =
  case r246TwoRequestCut (replayedSuffix (terminalResult node)) (LAdvance actor) (OInsert root Root component)
    (macroNativeWord originalTail) (r244ThirdSuffixWord segments node) of
    (_ ** start ** finish ** inserted ** rest ** (split, _, _, word)) =>
      MkR246ReachedContinuation start
        (appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
          (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node))
            (MoreTransitions finish (MoreTransitions inserted NoTransitions))))) rest
        (trans (appendTransitionsAssociative (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
          (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node))
            (MoreTransitions finish (MoreTransitions inserted NoTransitions)))) rest)
          (trans (cong (\tail => appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
            (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node)) tail))) split)
            (sym (swappedDecomposition (terminalResult node)))))
        (trans (r236NativeAppendCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
          (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node))
            (MoreTransitions finish (MoreTransitions inserted NoTransitions)))))
          (trans (plusFour (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))))
            (cong (\n => S (S (S n))) (ownerNeighborCoordinate (terminalBoundary node))))) word
  where
    0 plusFour : (n : Nat) -> n + 4 = S (S (S (S n)))
    plusFour Z = Refl
    plusFour (S n) = cong S (plusFour n)
