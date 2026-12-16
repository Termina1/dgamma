module DGamma.CP5L3R38PremiseChainAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared telescope for the full-result and vestigial-projection consumers.
||| Infer the dictionaries and original tapes from the actual SameInputs field.
public export
L3R38PremiseChainAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (protocol : RegistrationProtocol key value world error) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace) ->
  (conclusion : Type) -> Type
L3R38PremiseChainAt {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {initial} {leftFinal} {rightFinal} {leftTrace} {rightTrace}
  protocol sameInputs conclusion =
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
    (0 proposed : L3R37ProposedInput sameInputs) ->
    conclusion
