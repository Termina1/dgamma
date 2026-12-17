module DGamma.R243ConsecutiveFinalOrigins

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R243NodePhysicalOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any selected reached occurrence through the two actual seals
||| of a consecutive crossing, using its absolute ordinal at each node.
||| No step is selected by a matching payload.
public export
0 r243ConsecutiveFinalOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, middle, afterState, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial originalEnd} ->
  (front : Transitions initial before) -> {left : Transition before middle} ->
  {right : Transition middle afterState} -> {tail : Transitions afterState originalEnd} ->
  (firstDiamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (firstNode : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right tail firstDiamond) ->
  {next : SystemState name key value world error} ->
  {headEdge : Transition (swappedFinal firstDiamond) next} -> {rest : Transitions next (replayedFinal firstNode)} ->
  {secondDiamond : LocalRelationalDiamond name key world error value nameEq keyEq (movedLeft firstDiamond) headEdge} ->
  (secondNode : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace firstNode)
    (appendTransitions front (MoreTransitions (movedRight firstDiamond) NoTransitions))
    (movedLeft firstDiamond) headEdge rest secondDiamond) ->
  {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action (swappedTrace secondNode)) ->
  (reachedIndex, intermediateIndex, originalIndex : Nat) -> locatedActionOrdinal location = reachedIndex ->
  AdjacentSwapOrdinalRelation (S (transitionCount front)) reachedIndex intermediateIndex ->
  AdjacentSwapOrdinalRelation (transitionCount front) intermediateIndex originalIndex ->
  locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
    (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) location)) = originalIndex
r243ConsecutiveFinalOrigin front firstDiamond firstNode secondNode location reachedIndex intermediateIndex originalIndex
    reachedExact secondMove firstMove =
  r243NodePhysicalOrigin firstNode (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) location)
    intermediateIndex originalIndex
    (r243NodePhysicalOrigin secondNode location reachedIndex intermediateIndex reachedExact
      (replace {p = \point => AdjacentSwapOrdinalRelation point reachedIndex intermediateIndex}
        (sym (transitionPrefixLength front (movedRight firstDiamond))) secondMove))
    firstMove
