module DGamma.CP5L3R67SelectLeftBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R67SelectedBirths
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal R43 left query on the unchanged R37 left selector.
public export
0 l3r67SelectLeftBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37BilateralBirths inputs ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  L3R67SelectedBirths inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
l3r67SelectLeftBirths inputs births actor stamp atSource cell found parent owned ordinary =
  case birthsToRight births actor stamp atSource cell found parent owned ordinary of
    pair => MkL3R67SelectedBirths (commonBirthComponent pair) (sourceBirthParent pair) (peerBirthParent pair)
      (sourceInsertion pair) (peerInsertion pair) (trans atSource (cong Just (sourceInsertionStamp pair)))
      (peerInsertionCurrent pair)
      (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp pair)))
        (l3r37ForwardBirthCoordinate inputs actor stamp atSource ordinary pair))
