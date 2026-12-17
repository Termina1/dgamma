module DGamma.R243ConsecutivePlan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.R243ShiftedCrossingOrigins
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the two-node plan from the two actual replay results. Both
||| crossings involve the first node's original left edge. This global
||| plan is not a Cartesian derivation of two complete actor blocks.
public export
0 r243ConsecutivePlan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, middle, afterState, originalEnd : SystemState name key value world error} ->
  (source : Transitions initial originalEnd) ->
  (front : Transitions initial before) -> (left : Transition before middle) ->
  (right : Transition middle afterState) -> (tail : Transitions afterState originalEnd) ->
  (firstOrientation : AdjacentSwapOrientationEvidence left right) ->
  (firstDiamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (firstNode : AdjacentSwapResult name key world error value protocol nameEq keyEq source front left right tail firstDiamond) ->
  {next : SystemState name key value world error} ->
  (headEdge : Transition (swappedFinal firstDiamond) next) -> (rest : Transitions next (replayedFinal firstNode)) ->
  (secondOrientation : AdjacentSwapOrientationEvidence (movedLeft firstDiamond) headEdge) ->
  (secondDiamond : LocalRelationalDiamond name key world error value nameEq keyEq (movedLeft firstDiamond) headEdge) ->
  (secondNode : AdjacentSwapResult name key world error value protocol nameEq keyEq (swappedTrace firstNode)
    (appendTransitions front (MoreTransitions (movedRight firstDiamond) NoTransitions))
    (movedLeft firstDiamond) headEdge rest secondDiamond) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (swappedTrace secondNode) **
    (O19GlobalCrossingPlan name key world error value protocol nameEq keyEq source
       (identityActionRegistrationReplayCorrespondence source) chain
       [(transitionCount front, S (transitionCount front)), (transitionCount front, S (S (transitionCount front)))],
     finiteAdjacentSwapNodeCount chain = 2,
     {action : Action name key value world error} -> (location : LocatedActionOccurrence action (swappedTrace secondNode)) ->
     replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) location =
       replayActionOrigin (swappedOccurrenceCorrespondence firstNode)
         (replayActionOrigin (swappedOccurrenceCorrespondence secondNode) location)))
r243ConsecutivePlan {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    source front left right tail firstOrientation firstDiamond firstNode headEdge rest secondOrientation secondDiamond secondNode =
  (FiniteAdjacentSwapStep source front left right tail firstOrientation firstDiamond firstNode (swappedTrace secondNode) secondStep **
    (GlobalOriginPlanStep source front left right tail firstOrientation firstDiamond firstNode (swappedTrace secondNode) secondStep
      (identityActionRegistrationReplayCorrespondence source)
      (transitionCount front) (S (transitionCount front)) Refl (transitionPrefixLength front left)
      [(transitionCount front, S (S (transitionCount front)))]
      (GlobalOriginPlanStep (swappedTrace firstNode)
        (appendTransitions front (MoreTransitions (movedRight firstDiamond) NoTransitions))
        (movedLeft firstDiamond) headEdge rest secondOrientation secondDiamond secondNode (swappedTrace secondNode) FiniteAdjacentSwapDone
        (composeActionRegistrationReplayCorrespondence (identityActionRegistrationReplayCorrespondence source) (swappedOccurrenceCorrespondence firstNode))
        (transitionCount front) (S (S (transitionCount front)))
        (Builtin.fst (r243ShiftedCrossingOrigins front firstDiamond firstNode secondNode))
        (Builtin.snd (r243ShiftedCrossingOrigins front firstDiamond firstNode secondNode)) [] GlobalOriginPlanDone),
     Refl, \location => Refl))
  where
    0 secondStep : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (swappedTrace firstNode) (swappedTrace secondNode)
    secondStep = FiniteAdjacentSwapStep (swappedTrace firstNode)
      (appendTransitions front (MoreTransitions (movedRight firstDiamond) NoTransitions))
      (movedLeft firstDiamond) headEdge rest secondOrientation secondDiamond secondNode (swappedTrace secondNode) FiniteAdjacentSwapDone
