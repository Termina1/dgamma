module DGamma.CP5L3R38ResultAt

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The unchanged CP3 result at both maps of the supplied original input.
public export
L3R38ResultAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (protocol : RegistrationProtocol key value world error) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace) ->
  Type
L3R38ResultAt {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {leftTrace} {rightTrace} protocol sameInputs =
    ConfluenceResult name key world error value protocol nameEq keyEq
      leftTrace rightTrace (generatedGenerationBijection sameInputs)
      (currentNameBijection (endpointRenaming sameInputs))
