module DGamma.CP5L3R8ExactRosterDemands

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8ExactControlDemand
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Only demands at genuine present original coordinates are needed. This
||| finite indexed family asks for two equalities at genuinely blocked rows,
||| not for arbitrary ordinary fiber-relation certificates.
public export
0 L3R8ExactRosterDemands :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital -> Type
L3R8ExactRosterDemands {leftFinal} {rightFinal} {inputs} readback =
  All (\actor => L3R8ExactControlDemand (readbackControls readback actor))
    (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal)
