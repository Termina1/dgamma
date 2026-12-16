module DGamma.CP5L3R39ForwardQueryParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R39NativeParentReadback
import DGamma.CP5L3R39ReadNativeParents
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the exact forward R37 demand at the fixed input's raw image. Only
||| the exactBirths projection of the proposed input is used; not controls,
||| an additional endpoint premise, or a separately chosen map.
public export
0 l3r39ForwardQueryParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37BilateralBirths inputs ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  (pair : L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
    actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp **
    L3R39NativeParentReadback nameEq (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
      (sourceInsertion pair) (peerInsertion pair))
l3r39ForwardQueryParents inputs births alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case birthsToRight births actor stamp atSource cell found parent owned ordinary of
    pair => (pair ** l3r39ReadNativeParents (endpointRenaming inputs)
      (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))) alignedL alignedR
      (sourceInsertion pair) (peerInsertion pair) (trans atSource (cong Just (sourceInsertionStamp pair)))
      (peerInsertionCurrent pair)
      (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp pair)))
        (l3r37ForwardBirthCoordinate inputs actor stamp atSource ordinary pair)))
