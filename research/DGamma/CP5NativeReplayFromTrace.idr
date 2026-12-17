module DGamma.CP5NativeReplayFromTrace

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R14ReplayFromDiscipline
import DGamma.CP5L3R46ReachedSupportActive
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Build the internal proof capital from CP3's original one-trace premises.
||| Rank, provenance, endpoint well-formedness, and support are conclusions,
||| including the active/support equality of Lemma 70 (lines 2221–2234).
export
0 nativeReplayFromTrace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  RegistrationDiscipline protocol nameEq trace ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} finalState = True -> noFailedFibers finalState = True ->
  TraceComponentsTotal nameEq keyEq trace -> TraceIndependent name key world error value keyEq trace ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace
nativeReplayFromTrace nameEq keyEq protocol {initial} {finalState} trace aligned discipline wf empty quietEnd noFailure totality independent =
  l3r14ReplayFromDiscipline protocol nameEq keyEq trace aligned discipline wf empty quietEnd noFailure totality independent
    (l3r46ReachedSupportActive nameEq keyEq protocol finalState (MkReachedFromEmpty initial trace aligned empty wf)
      discipline quietEnd noFailure totality)
