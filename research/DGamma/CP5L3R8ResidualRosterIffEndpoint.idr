module DGamma.CP5L3R8ResidualRosterIffEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8AssembleFiniteEndpoint
import DGamma.CP5L3R8AssessedRowDemand
import DGamma.CP5L3R8AssessBlockedRow
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8ResidualReadbackDemand
import DGamma.CP5L3R8ResidualRosterDemands
import DGamma.CP5L3R8UseAssessedRowDemand
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Collect residuals from the actual checker, then prove they are precisely
||| necessary and sufficient for the original fixed-map target. If the
||| checker detects a global conflict, that roster demand is impossible.
export
0 l3r8ResidualRosterIffEndpoint :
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
  (readback : OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital) ->
  ( (L3R8ResidualRosterDemands uniqueL uniqueR matched readback ->
      SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)),
    (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) ->
      L3R8ResidualRosterDemands uniqueL uniqueR matched readback))
l3r8ResidualRosterIffEndpoint {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftFinal} {rightFinal}
  {inputs} {leftCapital} {rightCapital} uniqueL uniqueR matched readback =
  ( \demands => l3r8AssembleFiniteEndpoint readback (resolve (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal) demands),
    \target => readDemands (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal) target)
  where
    0 adapt : (actor : name) ->
      (observed : Either
        (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
        (BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor)) ->
      ( (L3R8ResidualReadbackDemand uniqueL uniqueR matched observed ->
          EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor),
        (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) ->
          L3R8ResidualReadbackDemand uniqueL uniqueR matched observed))
    adapt _ (Left ready) = (\_ => ready, \_ => ())
    adapt _ (Right cell) = l3r8UseAssessedRowDemand uniqueL uniqueR (l3r8AssessBlockedRow uniqueL uniqueR matched cell)

    0 resolve : (roster : List name) ->
      All (\actor => L3R8ResidualReadbackDemand uniqueL uniqueR matched (readbackControls readback actor)) roster ->
      All (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)) roster
    resolve [] [] = []
    resolve (actor :: rest) (demand :: remaining) = fst (adapt actor (readbackControls readback actor)) demand :: resolve rest remaining

    0 readDemands : (roster : List name) -> SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) ->
      All (\actor => L3R8ResidualReadbackDemand uniqueL uniqueR matched (readbackControls readback actor)) roster
    readDemands [] target = []
    readDemands (actor :: rest) target = snd (adapt actor (readbackControls readback actor)) target :: readDemands rest target
