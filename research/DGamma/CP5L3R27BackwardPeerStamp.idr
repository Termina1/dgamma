module DGamma.CP5L3R27BackwardPeerStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R27PeerStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the original backward generation map exactly when the supplied
||| scope arm preserves the backward raw image and not otherwise.
public export
0 l3r27BackwardPeerStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) -> (actor : name) ->
  (row : L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor finalR) ->
  L3R27PeerStamp nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL
    (renameBackward (chosen result) actor) (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
    (generationBackward (generatedGenerationBijection inputs) (MkRegistrationGeneration actor (ordinal row)))
l3r27BackwardPeerStamp {nameEq} inputs result actor row rejects = case backwardScope result actor of
  Right (_, opposite) => L3R27ScopeClosing opposite
  Left unchanged => case rightCurrentGenerationMapped (endpointRenaming inputs) actor
    (MkRegistrationGeneration actor (ordinal row)) (currentStamp row) of
      Left vestigial => void (rejects vestigial)
      Right (stamp ** (mapped, found)) => L3R27ScopeMapped unchanged stamp mapped
        (trans (cong (\keyAt => lookupCurrentGeneration @{nameEq} keyAt (leftFinalGenerations (generatedRegistrationTree inputs))) unchanged) found)
