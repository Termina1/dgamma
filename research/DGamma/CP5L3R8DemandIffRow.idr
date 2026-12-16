module DGamma.CP5L3R8DemandIffRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8BlockedComponentControl
import DGamma.CP5L3R8ExactControlDemand
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor one original control row through exactly its actual observed
||| demand. The resolved readback branch creates no obligation.
export
0 l3r8DemandIffRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (observed : Either
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor)) ->
  ( (L3R8ExactControlDemand observed -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor),
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor -> L3R8ExactControlDemand observed))
l3r8DemandIffRow uniqueL uniqueR (Left resolved) = (\_ => resolved, \_ => ())
l3r8DemandIffRow uniqueL uniqueR (Right cell) = l3r8BlockedComponentControl uniqueL uniqueR cell
