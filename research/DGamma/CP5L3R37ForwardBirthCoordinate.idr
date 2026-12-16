module DGamma.CP5L3R37ForwardBirthCoordinate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthPair
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The CP3 mapped arm, not a birth ancestry assumption, identifies the
||| historical image. Rejection of the other arm is the original query guard.
public export
0 l3r37ForwardBirthCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (child : name) -> (source : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (leftFinalGenerations (generatedRegistrationTree inputs)) = Just source ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) child endL) ->
  (births : L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
    child (renameForward (currentNameBijection (endpointRenaming inputs)) child) source) ->
  generationForward (generatedGenerationBijection inputs) source = registrationGeneration (peerInsertion births)
l3r37ForwardBirthCoordinate inputs child source found ordinary births =
  case leftCurrentGenerationMapped (endpointRenaming inputs) child source found of
    Left vestigial => void (ordinary vestigial)
    Right (_ ** (mapped, live)) => trans mapped
      (justInjective (trans (sym live) (peerInsertionCurrent births)))
