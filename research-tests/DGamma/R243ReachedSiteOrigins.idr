module DGamma.R243ReachedSiteOrigins

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R243ConsecutiveFinalOrigins
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the source coordinates of the three reached sites through
||| the very same chain used by the global crossing plan. The induced
||| original occurrence carries the reached site's action intrinsically.
public export
0 r243ReachedSiteOrigins :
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
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (swappedTrace secondNode)) ->
  (0 follows : {action : Action name key value world error} -> (location : LocatedActionOccurrence action (swappedTrace secondNode)) ->
    replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) location =
      replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
        (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) location)) ->
  {actor, root : name} -> {component : Component key value world error} ->
  (sites : R240ReachedSites actor root component (transitionCount front) (swappedTrace secondNode)) ->
  (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence (reachedBeginSite sites))) =
    S (transitionCount front),
   locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence (reachedFinishSite sites))) =
    S (S (transitionCount front)),
   locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (actualOccurrence (reachedRootSite sites))) =
    transitionCount front)
r243ReachedSiteOrigins front firstDiamond firstNode secondNode chain follows sites =
  (trans (cong locatedActionOrdinal (follows (actualOccurrence (reachedBeginSite sites))))
    (r243ConsecutiveFinalOrigin front firstDiamond firstNode secondNode (actualOccurrence (reachedBeginSite sites))
      (transitionCount front) (transitionCount front) (S (transitionCount front)) (actualOrdinal (reachedBeginSite sites))
      (AdjacentPrefixOrdinal reflexive) AdjacentMovedRightOrdinal),
   trans (cong locatedActionOrdinal (follows (actualOccurrence (reachedFinishSite sites))))
    (r243ConsecutiveFinalOrigin front firstDiamond firstNode secondNode (actualOccurrence (reachedFinishSite sites))
      (S (transitionCount front)) (S (S (transitionCount front))) (S (S (transitionCount front)))
      (trans (actualOrdinal (reachedFinishSite sites)) (plusCommutative (transitionCount front) 1))
      AdjacentMovedRightOrdinal (AdjacentSuffixOrdinal reflexive)),
   trans (cong locatedActionOrdinal (follows (actualOccurrence (reachedRootSite sites))))
    (r243ConsecutiveFinalOrigin front firstDiamond firstNode secondNode (actualOccurrence (reachedRootSite sites))
      (S (S (transitionCount front))) (S (transitionCount front)) (transitionCount front)
      (trans (actualOrdinal (reachedRootSite sites)) (plusCommutative (transitionCount front) 2))
      AdjacentMovedLeftOrdinal AdjacentMovedLeftOrdinal))
