module DGamma.R278CheckedRetireKeepsRow

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O20BlockEndRemainderSpike
import DGamma.R247ControlPhase
import DGamma.R264ControlRow

%default total
%unbound_implicits off

||| Retire stays present at the very next state, with unchanged lifecycle
||| activity, unlike Remove. This does not claim cleanliness or replayability.
public export
0 r278CheckedRetireKeepsRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} -> {parent : Parent name} -> {controlled : name} ->
  {before, afterState : SystemState name key value world error} -> {edge : Transition before afterState} ->
  (row : R264ControlRow nameEq keyEq parent controlled LocalRetire edge) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry afterState) = Just (retireFiber (controlFiber row)),
   isActive (fiberLifecycle (retireFiber (controlFiber row))) = isActive (fiberLifecycle (controlFiber row)))
r278CheckedRetireKeepsRow nameEq {controlled} row =
  case controlPhase row of
    R247RetirePhase tagged same =>
      (trans (cong (\state => lookupFiber @{nameEq} controlled (registry state)) same)
        (lookupReplacedFiber @{nameEq} controlled (controlFiber row) (retireFiber (controlFiber row)) (registry before) (controlLookup row)),
       o20RetireFiberActive (controlFiber row))
