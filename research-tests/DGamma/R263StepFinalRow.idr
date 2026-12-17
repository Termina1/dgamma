module DGamma.R263StepFinalRow

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R259StepAdvance
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the checked suffix replay's terminal control row. The seal tying
||| the exact next dependent tape to the replay identifies its final state.
public export
0 r263StepFinalRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (step : R259StepAdvance old) -> (owner : name) -> FiberControlMaybeRelated
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor old))))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor (nextRoot step)))))
r263StepFinalRow {name} {key} {world} {error} {value} {nameEq} old step owner =
  replace {p = \end => FiberControlMaybeRelated
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor old)))) (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry end))}
    (sym (cong DPair.fst (nextTapeExact step)))
    (controlPointwise (replayedControls (swappedEndpoint (adjacentResult (crossed step)))) owner)
