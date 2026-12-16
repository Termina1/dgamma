module DGamma.CP5L3R27ForwardPeerStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R27PeerStamp
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the unchanged branch uses the original forward generation map.
||| Its vestigial alternative is impossible at the queried left row.
public export
0 l3r27ForwardPeerStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (result : L3R18ChosenEndpoint nameEq keyEq inputs) -> (actor : name) ->
  (row : L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor finalL) ->
  L3R27PeerStamp nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR
    (renameForward (chosen result) actor) (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (generationForward (generatedGenerationBijection inputs) (MkRegistrationGeneration actor (ordinal row)))
l3r27ForwardPeerStamp {nameEq} inputs result actor row rejects = case forwardScope result actor of
  Right (_, opposite) => L3R27ScopeClosing opposite
  Left unchanged => case leftCurrentGenerationMapped (endpointRenaming inputs) actor
    (MkRegistrationGeneration actor (ordinal row)) (currentStamp row) of
      Left vestigial => void (rejects vestigial)
      Right (stamp ** (mapped, found)) => L3R27ScopeMapped unchanged stamp mapped
        (trans (cong (\keyAt => lookupCurrentGeneration @{nameEq} keyAt (rightFinalGenerations (generatedRegistrationTree inputs))) unchanged) found)
