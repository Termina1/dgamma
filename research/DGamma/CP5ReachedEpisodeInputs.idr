module DGamma.CP5ReachedEpisodeInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R46ReachedSupportActive
import DGamma.CP5TrivialAmbient
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the physical source data. Unlike ReplayInvariantBundle, there is
||| no transformed-origin or off-route commutation field.
public export
record ReachedTapeData
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  (protocol : RegistrationProtocol key value world error)
  {initial, final : SystemState name key value world error}
  (trace : Transitions initial final) where
  constructor MkReachedTapeData
  0 reachedAligned : AlignedTransitions name key world error value nameEq keyEq trace
  0 reachedDiscipline : RegistrationDiscipline protocol nameEq trace
  0 reachedValid0 : registryWellFormed @{nameEq} @{keyEq} initial = True
  0 reachedEmpty0 : bindings (registry initial) = []
  0 reachedQuiet : quiet @{nameEq} @{keyEq} final = True
  0 reachedHealthy : noFailedFibers final = True
  0 reachedTotal : TraceComponentsTotal nameEq keyEq trace
  0 reachedSilent : TraceNoAmbientWrites trace
  0 reachedFresh : UniqueRawNameInsertions name key world error value nameEq keyEq trace

public export
0 reachedEmptyWitness :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  ReachedTapeData nameEq keyEq protocol tape -> ReachedFromEmpty name key world error value nameEq keyEq final
reachedEmptyWitness {initial} {tape} cert = MkReachedFromEmpty initial tape
  (reachedAligned cert) (reachedEmpty0 cert) (reachedValid0 cert)

export
0 reachedSupportActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  ReachedTapeData nameEq keyEq protocol tape -> (actor : name) ->
  isSupported @{nameEq} @{keyEq} actor final = supportedActiveAt @{nameEq} actor final
reachedSupportActive {nameEq} {keyEq} {protocol} {final} cert =
  l3r46ReachedSupportActive nameEq keyEq protocol final (reachedEmptyWitness cert)
    (reachedDiscipline cert) (reachedQuiet cert) (reachedHealthy cert) (reachedTotal cert)

public export
record ReachedEpisodeInputs
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, endL, endR : SystemState name key value world error}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  (protocol : RegistrationProtocol key value world error)
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) where
  constructor MkReachedEpisodeInputs
  0 physicalLeft : ReachedTapeData nameEq keyEq protocol tapeL
  0 physicalRight : ReachedTapeData nameEq keyEq protocol tapeR
  0 physicalPaired : GeneratedOrchestrationPaired name key world error value nameEq tapeL tapeR
    (generatedGenerationBijection inputs)
