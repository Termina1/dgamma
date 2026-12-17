module DGamma.CP5L3R32LengthConfluenceObligation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R32LocatedGeneratedBirth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Statement only. Keeps the production quantifiers, both input maps and
||| the exact ConfluenceResult. Length matching is an additional premise.
public export
L3R32LengthConfluenceObligation : (name : Type) -> (key : Type) ->
  (value : key -> Type) -> (world, error : Type) -> Type
L3R32LengthConfluenceObligation name key value world error =
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (initial, leftFinal, rightFinal : SystemState name key value world error) ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  AlignedTransitions name key world error value nameEq keyEq leftTrace ->
  AlignedTransitions name key world error value nameEq keyEq rightTrace ->
  RegistrationDiscipline protocol nameEq leftTrace ->
  RegistrationDiscipline protocol nameEq rightTrace ->
  registryWellFormed @{nameEq} @{keyEq} initial = True ->
  bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} leftFinal = True ->
  quiet @{nameEq} @{keyEq} rightFinal = True ->
  noFailedFibers leftFinal = True ->
  noFailedFibers rightFinal = True ->
  TraceComponentsTotal nameEq keyEq leftTrace ->
  TraceComponentsTotal nameEq keyEq rightTrace ->
  TraceIndependent name key world error value keyEq leftTrace ->
  TraceIndependent name key world error value keyEq rightTrace ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace) ->
  (0 birthLengths : L3R32FixedBirthLengths sameInputs) ->
  ConfluenceResult name key world error value protocol nameEq keyEq leftTrace
    rightTrace (generatedGenerationBijection sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
