module DGamma.R245ThirdFinishCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R240SealedHead
import DGamma.R240FinishAtReturnedCut
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R245ThirdFinishHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Locate the one remaining two-by-two window crossing on the actual
||| third returned tape. The prefix contains the new Begin, the pair is
||| the moved terminal and the sealed Finish, and the remainder is intact.
public export
0 r245ThirdFinishCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  (reached : Transitions initial reachedEnd) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  (view : R240SuffixHead (replayedSuffix (terminalResult node)) (transitionAction (segmentFinishing segments)) **
    (transitionAction (suffixHead view) = LAdvance actor,
     transitionTag (suffixHead view) = LFinishTag,
     appendTransitions (appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
       (MoreTransitions (movedRight (terminalDiamond node)) NoTransitions))
       (MoreTransitions (movedLeft (terminalDiamond node)) (MoreTransitions (suffixHead view) (suffixRest view))) =
       swappedTrace (terminalResult node),
     transitionCount (appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
       (MoreTransitions (movedRight (terminalDiamond node)) NoTransitions)) =
       S (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node))))))
r245ThirdFinishCut {earlier} reached segments node =
  case r245ThirdFinishHead reached segments node of
    (view ** (request, tag)) => (view ** (request, tag,
      r240SecondDecomposition (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
        (terminalDiamond node) (terminalResult node) view,
      transitionPrefixLength (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
        (movedRight (terminalDiamond node))))
