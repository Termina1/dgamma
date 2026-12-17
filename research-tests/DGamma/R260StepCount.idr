module DGamma.R260StepCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R259StepAdvance
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual returned cursor has exactly the source count by its own seal.
public export
0 r260StepCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> transitionCount (cursorTrace (rootCursor (nextRoot step))) = transitionCount (cursorTrace (rootCursor old))
r260StepCount old step = trans (cong (\tape => transitionCount (DPair.snd tape)) (nextTapeExact step))
  (o19AdjacentResultCount (cursorTrace (rootCursor old)) (beforeActionOccurrence (actualOccurrence (rootSite old)))
    (locatedTransition (actualOccurrence (rootSite old))) (headEdge step) (headRest step)
    (adjacentDiamond (crossed step)) (adjacentResult (crossed step)))
