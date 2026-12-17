module DGamma.CP5L3R37BackwardBirthCoordinate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R37ExactBirthPair
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The CP3 mapped arm, not a birth ancestry assumption, identifies the
||| historical preimage. Rejection of the other arm is the original query guard.
public export
0 l3r37BackwardBirthCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (child : name) -> (source : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (rightFinalGenerations (generatedRegistrationTree inputs)) = Just source ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) child endR) ->
  (births : L3R37ExactBirthPair nameEq tapeR tapeL (leftFinalGenerations (generatedRegistrationTree inputs))
    child (renameBackward (currentNameBijection (endpointRenaming inputs)) child) source) ->
  generationBackward (generatedGenerationBijection inputs) source = registrationGeneration (peerInsertion births)
l3r37BackwardBirthCoordinate inputs child source found ordinary births =
  case rightCurrentGenerationMapped (endpointRenaming inputs) child source found of
    Left vestigial => void (ordinary vestigial)
    Right (_ ** (mapped, live)) => trans mapped
      (justInjective (trans (sym live) (peerInsertionCurrent births)))
