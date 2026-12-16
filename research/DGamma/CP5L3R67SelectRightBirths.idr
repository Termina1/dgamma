module DGamma.CP5L3R67SelectRightBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37BackwardBirthCoordinate
import DGamma.CP5L3R67SelectedBirths
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal R43 right query on the unchanged R37 right selector.
||| The historical inverse law puts its selected births in R43 orientation.
public export
0 l3r67SelectRightBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37BilateralBirths inputs ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  L3R67SelectedBirths inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
l3r67SelectRightBirths inputs births actor stamp atSource cell found parent owned ordinary =
  case birthsToLeft births actor stamp atSource cell found parent owned ordinary of
    pair => MkL3R67SelectedBirths (commonBirthComponent pair) (peerBirthParent pair) (sourceBirthParent pair)
      (peerInsertion pair) (sourceInsertion pair) (peerInsertionCurrent pair) (trans atSource (cong Just (sourceInsertionStamp pair)))
      (trans (cong (generationForward (generatedGenerationBijection inputs))
        (sym (l3r37BackwardBirthCoordinate inputs actor stamp atSource ordinary pair)))
        (trans (generationRightInverse (generatedGenerationBijection inputs) stamp) (sourceInsertionStamp pair)))
