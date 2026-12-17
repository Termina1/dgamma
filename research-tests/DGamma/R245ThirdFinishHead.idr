module DGamma.R245ThirdFinishHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R240SealedHead
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the real Finish cell at the start of the third replay's suffix.
||| Its actual rule tag is recovered at the sealed occurrence, independently
||| of the request word (which could not distinguish Finish from Iter).
public export
0 r245ThirdFinishHead :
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
    (transitionAction (suffixHead view) = LAdvance actor, transitionTag (suffixHead view) = LFinishTag))
r245ThirdFinishHead {name} {key} {world} {error} {value} {nameEq} {keyEq} {earlier} {actor} reached segments node =
  certify (r240SealedHead nameEq keyEq (segmentFinishing segments)
    (MoreTransitions (segmentRoot segments) (segmentSuffix segments))
    (replayedSuffix (terminalResult node)) (sealedSuffixReplay (terminalResult node)))
  where
    0 certify : (view : R240SuffixHead (replayedSuffix (terminalResult node)) (transitionAction (segmentFinishing segments))) ->
      (selected : R240SuffixHead (replayedSuffix (terminalResult node)) (transitionAction (segmentFinishing segments)) **
        (transitionAction (suffixHead selected) = LAdvance actor, transitionTag (suffixHead selected) = LFinishTag))
    certify view = (view ** (trans (suffixAction view) (segmentFinishingAction segments),
      trans (r240SealedHeadTag reached (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
        (ownerTerminal (terminalBoundary node)) (segmentOpening segments) (segmentFinishing segments)
        (MoreTransitions (segmentRoot segments) (segmentSuffix segments)) (terminalDiamond node) (terminalResult node) view)
        (segmentFinishingTag segments)))
