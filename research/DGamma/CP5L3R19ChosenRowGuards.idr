module DGamma.CP5L3R19ChosenRowGuards

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R18UnchangedGenerationCoupling
import DGamma.CP5L3R19ChosenConfluenceResult
import Decidable.Equality

%default total
%unbound_implicits off

||| Consumer replacement for the CP3 directional generation readers.
||| Left is genuinely the old alternative (vestigial or mapped),
||| transported to the chosen coordinate. Right is a separate exception
||| with both stamped rows, never a proof of historical coupling.
public export
0 l3r19ChosenRowGuards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  (result : L3R19ChosenConfluenceResult name key world error value protocol nameEq keyEq inputs) ->
  ( ((actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      Either
        (Either
          (VestigialEndpointGeneration name key world error value nameEq keyEq
            (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL)
          (opposite : RegistrationGeneration name **
            (generationForward (generatedGenerationBijection inputs) stamp = opposite,
             lookupCurrentGeneration @{nameEq} (renameForward (chosen (chosenControl result)) actor)
               (rightFinalGenerations (generatedRegistrationTree inputs)) = Just opposite)))
        ( L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
            (leftDeletedGenerations (generatedRegistrationTree inputs)) endL actor,
          L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
            (rightDeletedGenerations (generatedRegistrationTree inputs)) endR (renameForward (chosen (chosenControl result)) actor))),
    ((actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      Either
        (Either
          (VestigialEndpointGeneration name key world error value nameEq keyEq
            (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR)
          (opposite : RegistrationGeneration name **
            (generationBackward (generatedGenerationBijection inputs) stamp = opposite,
             lookupCurrentGeneration @{nameEq} (renameBackward (chosen (chosenControl result)) actor)
               (leftFinalGenerations (generatedRegistrationTree inputs)) = Just opposite)))
        ( L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
            (rightDeletedGenerations (generatedRegistrationTree inputs)) endR actor,
          L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
            (leftDeletedGenerations (generatedRegistrationTree inputs)) endL (renameBackward (chosen (chosenControl result)) actor))) )
l3r19ChosenRowGuards result = case l3r18UnchangedGenerationCoupling (chosenControl result) of
  (unchangedL, unchangedR) =>
    ( \actor, stamp, found => case forwardScope (chosenControl result) actor of
        Left same => Left (unchangedL actor same stamp found)
        Right moved => Right moved,
      \actor, stamp, found => case backwardScope (chosenControl result) actor of
        Left same => Left (unchangedR actor same stamp found)
        Right moved => Right moved )
