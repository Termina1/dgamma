module DGamma.R261MovedRightSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240ActualOutcome
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R259StepAdvance
import Decidable.Equality

%default total
%unbound_implicits off

||| The crossed head is measured at the very first slot of the swapped
||| pair, from the literal movedRight edge in swappedDecomposition.
public export
0 r261MovedRightSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) ->
  R239MeasuredSite (transitionAction (headEdge step)) (transitionTag (headEdge step)) position
    (cursorTrace (rootCursor (nextRoot step)))
r261MovedRightSite old step = replace {p = \cap => R239MeasuredSite (transitionAction (headEdge step))
    (transitionTag (headEdge step)) position (DPair.snd cap)} (sym (nextTapeExact step))
    (r240MeasureLabelled (swappedTrace (adjacentResult (crossed step)))
      (beforeActionOccurrence (actualOccurrence (rootSite old)))
      (movedRight (adjacentDiamond (crossed step)))
      (MoreTransitions (movedLeft (adjacentDiamond (crossed step))) (replayedSuffix (adjacentResult (crossed step))))
      (sym (swappedDecomposition (adjacentResult (crossed step))))
      (movedRightAction (adjacentDiamond (crossed step))) (movedRightTag (adjacentDiamond (crossed step)))
      (actualOrdinal (rootSite old)))
