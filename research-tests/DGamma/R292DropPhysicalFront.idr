module DGamma.R292DropPhysicalFront

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike

%default total
%unbound_implicits off

||| Strip a literal prefix from a physical hit measured beyond it.
||| The transition index is unchanged; no occurrence search is involved.
public export
0 r292DropPhysicalFront :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last, before, afterState : SystemState name key value world error} ->
  {step : Transition before afterState} ->
  (front : Transitions first cut) -> (rest : Transitions cut last) -> (slot : Nat) ->
  O19PhysicalAt step (transitionCount front + slot) (appendTransitions front rest) ->
  O19PhysicalAt step slot rest
r292DropPhysicalFront NoTransitions _ _ hit = hit
r292DropPhysicalFront (MoreTransitions _ tail) rest slot (PhysicalTail hit) =
  r292DropPhysicalFront tail rest slot hit
