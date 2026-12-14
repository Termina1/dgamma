module DGamma.CP5L3R8ExactRosterIffEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8AssembleFiniteEndpoint
import DGamma.CP5L3R8DemandIffRow
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8ExactControlDemand
import DGamma.CP5L3R8ExactRosterDemands
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessary AND sufficient exact finite demands for the original target.
||| The forward implication is a restricted twin body. The reverse one
||| prevents the demands from hiding a strict extra assumption on the target.
export
0 l3r8ExactRosterIffEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (readback : OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital) ->
  ( (L3R8ExactRosterDemands readback -> SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)),
    (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) -> L3R8ExactRosterDemands readback))
l3r8ExactRosterIffEndpoint {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftFinal} {rightFinal} {inputs}
  uniqueL uniqueR readback =
  ( \demands => l3r8AssembleFiniteEndpoint readback (resolve (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal) demands),
    \target => readDemands (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal) target)
  where
    0 resolve : (roster : List name) ->
      All (\actor => L3R8ExactControlDemand (readbackControls readback actor)) roster ->
      All (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)) roster
    resolve [] [] = []
    resolve (actor :: rest) (demand :: remaining) =
      fst (l3r8DemandIffRow uniqueL uniqueR (readbackControls readback actor)) demand :: resolve rest remaining

    0 readDemands : (roster : List name) -> SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) ->
      All (\actor => L3R8ExactControlDemand (readbackControls readback actor)) roster
    readDemands [] target = []
    readDemands (actor :: rest) target =
      snd (l3r8DemandIffRow uniqueL uniqueR (readbackControls readback actor)) (controlsModuloVestigial target actor) ::
      readDemands rest target
