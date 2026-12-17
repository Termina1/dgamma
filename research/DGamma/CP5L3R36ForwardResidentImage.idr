module DGamma.CP5L3R36ForwardResidentImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R36ForwardHistoryImage
import Decidable.Equality

%default total
%unbound_implicits off

||| Resolve a generated, non-vestigial query of the original CP3 input.
||| Retain the actual R18 resident pair at the supplied map, with its exact
||| peer stamp identified as the historical image. No A9 is read here.
public export
0 l3r36ForwardResidentImage :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (births : L3R18FixedBirthEvidence protocol inputs) ->
  (actor, site, parent : Nat) -> (cell : Fiber Nat Void (const Unit) Unit Void) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) =
    Just (MkRegistrationGeneration actor site) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cell -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration Nat Void Unit Void (const Unit) nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  (paired : L3R18MatchedResidentBirth protocol (left births) (right births)
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightFinalGenerations (generatedRegistrationTree inputs)) actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor) site **
    generationForward (generatedGenerationBijection inputs) (MkRegistrationGeneration actor site) =
      MkRegistrationGeneration (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (rightSite paired))
l3r36ForwardResidentImage inputs births actor site parent cell atSource found generated nonVestigial =
  coordinate (forwardBirths births actor site parent cell atSource found generated nonVestigial)
  where
    0 coordinate : (paired : L3R18MatchedResidentBirth protocol (left births) (right births)
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (rightFinalGenerations (generatedRegistrationTree inputs)) actor
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) site) ->
      (result : L3R18MatchedResidentBirth protocol (left births) (right births)
        (leftFinalGenerations (generatedRegistrationTree inputs))
        (rightFinalGenerations (generatedRegistrationTree inputs)) actor
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) site **
        generationForward (generatedGenerationBijection inputs) (MkRegistrationGeneration actor site) =
          MkRegistrationGeneration (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (rightSite result))
    coordinate paired = (paired ** l3r36ForwardHistoryImage (endpointRenaming inputs) actor
      (MkRegistrationGeneration actor site)
      (MkRegistrationGeneration (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (rightSite paired))
      atSource nonVestigial (sameStamp (rightResident paired)))
