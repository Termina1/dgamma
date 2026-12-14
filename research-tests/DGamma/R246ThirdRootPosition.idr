module DGamma.R246ThirdRootPosition

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R236NativeTape
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R244ThirdSuffixWord
import DGamma.R246TwoRequestCut
import Decidable.Equality

%default total
%unbound_implicits off

||| The selected root occurs after the real Finish in the third reached
||| word. The located occurrence uses the actual checked suffix objects;
||| its ordinal has moved by two from the original R239 root coordinate.
public export
0 r246ThirdRootPosition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  (birth : LocatedActionOccurrence (OInsert root Root component) (swappedTrace (terminalResult node)) **
    locatedActionOrdinal birth = S (S (transitionCount (appendTransitions earlier core))))
r246ThirdRootPosition {earlier} {originalTail} {actor} {root} {component} segments node =
  case r246TwoRequestCut (replayedSuffix (terminalResult node)) (LAdvance actor) (OInsert root Root component)
    (macroNativeWord originalTail) (r244ThirdSuffixWord segments node) of
    (before ** afterState ** finish ** inserted ** rest ** (split, _, request, _)) =>
      (MkLocatedActionOccurrence before afterState
        (appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
          (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node))
            (MoreTransitions finish NoTransitions)))) inserted rest request
        (trans (appendTransitionsAssociative (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
          (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node))
            (MoreTransitions finish NoTransitions))) (MoreTransitions inserted rest))
          (trans (cong (\tail => appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
            (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node)) tail))) split)
            (sym (swappedDecomposition (terminalResult node))))) **
       trans (r236NativeAppendCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
          (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node))
            (MoreTransitions finish NoTransitions))))
          (trans (plusThree (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))))
            (cong (\n => S (S n)) (ownerNeighborCoordinate (terminalBoundary node)))))
  where
    0 plusThree : (n : Nat) -> n + 3 = S (S (S n))
    plusThree Z = Refl
    plusThree (S n) = cong S (plusThree n)
