module DGamma.CP5L3R41BackwardParentNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R39BackwardQueryParents
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39NativeParentReadback
import DGamma.CP5L3R39ParentQueryCriterion
import DGamma.CP5L3R41ReadReturnedBackward
import DGamma.CP5L3R41ReturnedBilateralBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At a right-hand query, keep the historical parent equation in the
||| original left-to-right orientation. R39 classifies the exact original
||| births; the literal returned ordinary row forces the closing equality.
public export
0 l3r41BackwardParentNecessity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  (pair : L3R37ExactBirthPair nameEq tapeR tapeL (leftFinalGenerations (generatedRegistrationTree inputs))
    actor (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) stamp **
    Either (renameForward (currentNameBijection (endpointRenaming inputs)) (peerBirthParent pair) = sourceBirthParent pair)
      (closing : L3R39ClosingParentCase nameEq (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
        tapeL tapeR (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (peerBirthParent pair)
        actor (sourceBirthParent pair) (commonBirthComponent pair) (commonBirthComponent pair)
        (registrationOrdinal (peerInsertion pair)) (registrationOrdinal (sourceInsertion pair)) **
        generationForward (generatedGenerationBijection inputs)
          (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
        activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))))
l3r41BackwardParentNecessity {name} {key} {world} {error} {value}
    inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case l3r39BackwardQueryParents inputs (l3r41ReturnedBilateralBirths inputs result alignedL alignedR)
    alignedL alignedR actor stamp atSource cell found parent owned ordinary of
      (pair ** native) => case l3r39ParentQueryCriterion native of
        Left retained => (pair ** Left (readImage (finalOwnedL native) (finalOwnedR native) retained))
        Right (closing ** (_, needsHistory)) => case l3r41ReadReturnedBackward inputs result actor cell found ordinary of
          (peer ** (peerFound, related)) => (pair ** Right (closing ** needsHistory
            (replace {p = \r => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent (finalCellL native)) r}
              (cong fiberParent (justInjective (trans (sym found) (finalReadR native))))
              (replace {p = \l => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) l (fiberParent cell)}
                (cong fiberParent (justInjective (trans (sym peerFound) (finalReadL native))))
                (snd (l3r27OrdinaryStaticFields related))))))
  where
    0 readImage : {actualL, actualR : Parent name} -> {parentL, parentR : name} ->
      actualL = ChildOf parentL -> actualR = ChildOf parentR ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) actualL actualR ->
      renameForward (currentNameBijection (endpointRenaming inputs)) parentL = parentR
    readImage Refl Refl (ChildrenRelated exact) = exact
