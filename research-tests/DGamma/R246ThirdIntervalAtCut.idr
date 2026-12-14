module DGamma.R246ThirdIntervalAtCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalFinite
import DGamma.R244TerminalSwap
import DGamma.R245ReplayCutFactorization
import DGamma.R246ThreeSealedSuffix
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Globalize the three-seal result at the actual shared terminal cut. The
||| prefix equation is a pointwise observation of the exact two-node prefix;
||| it identifies maps, rather than assuming an interval transport theorem.
public export
0 r246ThirdIntervalAtCut :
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
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component (swappedTrace second)) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (swappedTrace second)) ->
  (0 link : {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (swappedTrace second)) ->
    replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit =
      replayActionOrigin (swappedOccurrenceCorrespondence first) (replayActionOrigin (swappedOccurrenceCorrespondence second) hit)) ->
  (low, high : Nat) -> LTE (S (S (S (S (transitionCount (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))))))) low ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action (swappedTrace (terminalResult node))) ->
  LTE low (locatedActionOrdinal hit) -> LT (locatedActionOrdinal hit) high ->
  (origin : LocatedActionOccurrence action source **
    (origin = replayActionOrigin (finiteDerivationOccurrenceCorrespondence (o19AppendFinite chain
        (r244TerminalFinite (swappedTrace second) segments node))) hit,
     locatedActionOrdinal origin = locatedActionOrdinal hit,
     LTE low (locatedActionOrdinal origin), LT (locatedActionOrdinal origin) high,
     transitionTag (locatedTransition origin) = transitionTag (locatedTransition hit)))
r246ThirdIntervalAtCut earlier core firstDiamond first second segments node@(MkR244TerminalSwap boundary _ _ result)
    chain link low high beyond hit lower upper =
  case r245ReplayCutFactorization chain (r244TerminalFinite (swappedTrace second) segments node) of
    (_, _, actions, _) =>
      case r246ThreeSealedSuffix (appendTransitions earlier core) first
        (appendTransitions (appendTransitions earlier core) (MoreTransitions (movedRight firstDiamond) NoTransitions)) second
        (appendTransitions earlier (ownerBeforeLast boundary)) result
        (sym (ownerNeighborCoordinate boundary)) (transitionPrefixLength (appendTransitions earlier core) (movedRight firstDiamond))
        low high beyond hit lower upper of
        (origin ** (exact, ordinal, lowerSource, upperSource, tag)) =>
          (origin ** (trans exact (sym (trans (actions hit) (link (replayActionOrigin (swappedOccurrenceCorrespondence result) hit)))),
            ordinal, lowerSource, upperSource, tag))
