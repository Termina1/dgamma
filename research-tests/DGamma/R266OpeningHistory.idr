module DGamma.R266OpeningHistory

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259LocalRootChain
import DGamma.R259RootRun
import DGamma.R259StepAdvance
import DGamma.R261RunEndsAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Extract the actual native chain from the accepted opening/body run.
||| This starts on the block's own source tape, not the cursor's earlier
||| registration-history base, which may be a different trace.
public export
0 r266OpeningHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached -> FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor packet)) (cursorTrace (rootCursor reached))
r266OpeningHistory R261EndsDone = FiniteAdjacentSwapDone
r266OpeningHistory {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {packet}
    (R261EndsAdvanced step _ later) =
  o19AppendFinite
    (replace {p = \cap => FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
      (cursorTrace (rootCursor packet)) (DPair.snd cap)} (sym (nextTapeExact step))
      (r259LocalRootChain (cursorTrace (rootCursor packet)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
        (locatedTransition (actualOccurrence (rootSite packet))) (headEdge step) (headRest step)
        (locatedAction (actualOccurrence (rootSite packet))) (crossed step))) (r266OpeningHistory later)
