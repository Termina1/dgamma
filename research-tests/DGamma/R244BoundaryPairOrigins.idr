module DGamma.R244BoundaryPairOrigins

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R244ThirdCrossingOrigins
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize the ordinal calculation to the physical terminal cut on
||| the exact second tape. All count equations come from the front geometry.
public export
0 r244BoundaryPairOrigins :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, rootEnd, sourceLifeStart, sourceEnd, next, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} ->
  (earlier : Transitions initial coreStart) -> (core : Transitions coreStart cut) ->
  {firstLeft : Transition cut rootEnd} -> {firstRight : Transition rootEnd sourceLifeStart} ->
  {firstSuffix : Transitions sourceLifeStart sourceEnd} ->
  (firstDiamond : LocalRelationalDiamond name key world error value nameEq keyEq firstLeft firstRight) ->
  (first : AdjacentSwapResult name key world error value protocol nameEq keyEq source (appendTransitions earlier core)
    firstLeft firstRight firstSuffix firstDiamond) ->
  {secondRight : Transition (swappedFinal firstDiamond) next} -> {secondSuffix : Transitions next (replayedFinal first)} ->
  {secondDiamond : LocalRelationalDiamond name key world error value nameEq keyEq (movedLeft firstDiamond) secondRight} ->
  (second : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace first)
    (appendTransitions (appendTransitions earlier core) (MoreTransitions (movedRight firstDiamond) NoTransitions))
    (movedLeft firstDiamond) secondRight secondSuffix secondDiamond) ->
  {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component (swappedTrace second)) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
     (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentLeftNodeOccurrence (terminalResult node)))) =
       transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node))),
   locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
     (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentRightNodeOccurrence (terminalResult node)))) =
       S (transitionCount (appendTransitions earlier core)))
r244BoundaryPairOrigins earlier core firstDiamond first second segments node =
  qualify (r244ThirdCrossingOrigins (appendTransitions earlier core) first
    (appendTransitions (appendTransitions earlier core) (MoreTransitions (movedRight firstDiamond) NoTransitions)) second
    (appendTransitions earlier (ownerBeforeLast (terminalBoundary node))) (terminalResult node)
    (sym (ownerNeighborCoordinate (terminalBoundary node)))
    (transitionPrefixLength (appendTransitions earlier core) (movedRight firstDiamond)))
  where
    0 qualify :
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentLeftNodeOccurrence (terminalResult node)))) =
          transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node))),
       locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentRightNodeOccurrence (terminalResult node)))) =
          S (S (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))))) ->
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentLeftNodeOccurrence (terminalResult node)))) =
          transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node))),
       locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence first)
        (replayActionOrigin (swappedOccurrenceCorrespondence second) (adjacentRightNodeOccurrence (terminalResult node)))) =
          S (transitionCount (appendTransitions earlier core)))
    qualify (leftOrigin, rightOrigin) = (leftOrigin, trans rightOrigin (cong S (ownerNeighborCoordinate (terminalBoundary node))))
