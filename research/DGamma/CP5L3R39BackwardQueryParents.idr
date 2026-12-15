module DGamma.CP5L3R39BackwardQueryParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R37BackwardBirthCoordinate
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R39NativeParentReadback
import DGamma.CP5L3R39ReadNativeParents
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the exact backward R37 demand at the fixed input's raw preimage.
||| The output keeps the original left-to-right orientation. Its child
||| stamp equation uses the historical inverse law, not the raw inverse.
public export
0 l3r39BackwardQueryParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37BilateralBirths inputs ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  (pair : L3R37ExactBirthPair nameEq tapeR tapeL (leftFinalGenerations (generatedRegistrationTree inputs))
    actor (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) stamp **
    L3R39NativeParentReadback nameEq (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
      (peerInsertion pair) (sourceInsertion pair))
l3r39BackwardQueryParents inputs births alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case birthsToLeft births actor stamp atSource cell found parent owned ordinary of
    pair => (pair ** l3r39ReadNativeParents (endpointRenaming inputs)
      (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))) alignedL alignedR
      (peerInsertion pair) (sourceInsertion pair) (peerInsertionCurrent pair)
      (trans atSource (cong Just (sourceInsertionStamp pair)))
      (trans (cong (generationForward (generatedGenerationBijection inputs))
        (sym (l3r37BackwardBirthCoordinate inputs actor stamp atSource ordinary pair)))
        (trans (generationRightInverse (generatedGenerationBijection inputs) stamp) (sourceInsertionStamp pair))))
