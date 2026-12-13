module DGamma.R243ShiftedCrossingOrigins

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R243NodePhysicalOrigin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The second node crosses the first node's moved left edge with the
||| next real suffix edge. Through the FIRST node those two positions
||| originate at the first left index and at the untouched suffix index.
public export
0 r243ShiftedCrossingOrigins :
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
  (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence firstNode) (adjacentLeftNodeOccurrence secondNode)) = transitionCount front,
   locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence firstNode) (adjacentRightNodeOccurrence secondNode)) = S (S (transitionCount front)))
r243ShiftedCrossingOrigins front firstDiamond firstNode secondNode =
  (r243NodePhysicalOrigin firstNode (adjacentLeftNodeOccurrence secondNode)
    (S (transitionCount front)) (transitionCount front) (transitionPrefixLength front (movedRight firstDiamond)) AdjacentMovedLeftOrdinal,
   r243NodePhysicalOrigin firstNode (adjacentRightNodeOccurrence secondNode)
    (S (S (transitionCount front))) (S (S (transitionCount front)))
    (trans (transitionPrefixLength (appendTransitions front (MoreTransitions (movedRight firstDiamond) NoTransitions))
      (movedLeft firstDiamond)) (cong S (transitionPrefixLength front (movedRight firstDiamond))))
    (AdjacentSuffixOrdinal reflexive))
