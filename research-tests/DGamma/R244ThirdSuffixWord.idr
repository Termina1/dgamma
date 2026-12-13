module DGamma.R244ThirdSuffixWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R242Segments
import DGamma.R242NativeWord
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the third result's own seal: exact Finish and root requests,
||| then the original arbitrary native tail. No claim of endpoint equality.
public export
0 r244ThirdSuffixWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  macroNativeWord (replayedSuffix (terminalResult node)) = LAdvance actor :: OInsert root Root component :: macroNativeWord originalTail
r244ThirdSuffixWord {nameEq} {keyEq} {originalTail} {actor} {root} {component} segments node =
  trans (sym (r242NativeWordObservation (replayedSuffix (terminalResult node))))
    (trans (o19SealedActionWord nameEq keyEq (sealedSuffixReplay (terminalResult node)))
      (trans (cong (\request => request :: transitionAction (segmentRoot segments) :: o19ActionWord (segmentSuffix segments))
        (segmentFinishingAction segments))
        (trans (cong (\request => LAdvance actor :: request :: o19ActionWord (segmentSuffix segments)) (segmentRootAction segments))
          (cong (\requests => LAdvance actor :: OInsert root Root component :: requests)
            (trans (r242NativeWordObservation (segmentSuffix segments)) (segmentSuffixRequests segments))))))
