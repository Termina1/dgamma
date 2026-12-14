module DGamma.CP5L3R8ResidualRosterDemands

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8ResidualReadbackDemand
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| ALL residual demands after the native checker, not just the first
||| unresolved row displayed by the diagnostic endpoint assessment.
public export
0 L3R8ResidualRosterDemands :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital -> Type
L3R8ResidualRosterDemands {leftFinal} {rightFinal} {inputs} uniqueL uniqueR matched readback =
  All (\actor => L3R8ResidualReadbackDemand uniqueL uniqueR matched (readbackControls readback actor))
    (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal)
