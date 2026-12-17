module DGamma.R269OpeningSweep

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259LocalRootChain
import DGamma.R259RootCrossing
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R261RunEndsAt
import DGamma.R266OpeningHistory
import DGamma.R269AppendSweep
import DGamma.R269RetapeSweep
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Use the literal R266 opening history, whose local node comes from the
||| R259 step's seal and whose tail starts at that very returned cursor.
public export
0 r269OpeningSweep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  (observed : R261RunEndsAt run reached) -> R269Sweep position reachedAt (r266OpeningHistory observed)
r269OpeningSweep R261EndsDone = R269SweepDone
r269OpeningSweep {packet} (R261EndsAdvanced step _ later) = r269AppendSweep
  (r269RetapeSweep (sym (nextTapeExact step))
    (r259LocalRootChain (cursorTrace (rootCursor packet)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (locatedTransition (actualOccurrence (rootSite packet))) (headEdge step) (headRest step)
      (locatedAction (actualOccurrence (rootSite packet))) (crossed step))
    (R269SweepStep (actualOrdinal (rootSite packet)) R269SweepDone)) (r269OpeningSweep later)
