module DGamma.CP5L3R18UnchangedGenerationCoupling

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import Decidable.Equality

%default total
%unbound_implicits off

||| On unchanged rows, use the original CP3 coupling (including the old
||| vestigial alternative) in both directions. The changed cases are not
||| routed through this eliminator or through the historical map.
public export
0 l3r18UnchangedGenerationCoupling :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) ->
  ( ((actor : name) ->
      renameForward (chosen result) actor = renameForward (currentNameBijection (endpointRenaming inputs)) actor ->
      (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      Either
        (VestigialEndpointGeneration name key world error value nameEq keyEq
          (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL)
        (opposite : RegistrationGeneration name **
          (generationForward (generatedGenerationBijection inputs) stamp = opposite,
           lookupCurrentGeneration @{nameEq} (renameForward (chosen result) actor)
             (rightFinalGenerations (generatedRegistrationTree inputs)) = Just opposite))),
    ((actor : name) ->
      renameBackward (chosen result) actor = renameBackward (currentNameBijection (endpointRenaming inputs)) actor ->
      (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
      Either
        (VestigialEndpointGeneration name key world error value nameEq keyEq
          (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR)
        (opposite : RegistrationGeneration name **
          (generationBackward (generatedGenerationBijection inputs) stamp = opposite,
           lookupCurrentGeneration @{nameEq} (renameBackward (chosen result) actor)
             (leftFinalGenerations (generatedRegistrationTree inputs)) = Just opposite))) )
l3r18UnchangedGenerationCoupling {nameEq} {inputs} result =
  ( \actor, same, stamp, found => case leftCurrentGenerationMapped (endpointRenaming inputs) actor stamp found of
      Left vestigial => Left vestigial
      Right (opposite ** (historical, current)) => Right (opposite ** (historical,
        trans (cong (\n => lookupCurrentGeneration @{nameEq} n (rightFinalGenerations (generatedRegistrationTree inputs))) same) current)),
    \actor, same, stamp, found => case rightCurrentGenerationMapped (endpointRenaming inputs) actor stamp found of
      Left vestigial => Left vestigial
      Right (opposite ** (historical, current)) => Right (opposite ** (historical,
        trans (cong (\n => lookupCurrentGeneration @{nameEq} n (leftFinalGenerations (generatedRegistrationTree inputs))) same) current)) )
