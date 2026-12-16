module DGamma.CP5L3R40ForwardParentNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R39NativeParentReadback
import DGamma.CP5L3R39ParentQueryCriterion
import DGamma.CP5L3R39ReadNativeParents
import DGamma.CP5L3R40ForwardBirthNecessity
import DGamma.CP5L3R40ReadReturnedOrdinary
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity, not a parent producer for R37's input telescope. The two
||| births are recovered from the result. In the both-closing arm, feed
||| R39 the raw parent relation of the actual returned ordinary cells;
||| the output is the historical equation at the actual closing cuts.
public export
0 l3r40ForwardParentNecessity :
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
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  (pair : L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
    actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp **
    Either (renameForward (currentNameBijection (endpointRenaming inputs)) (sourceBirthParent pair) = peerBirthParent pair)
      (closing : L3R39ClosingParentCase nameEq (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
        tapeL tapeR actor (sourceBirthParent pair) (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (peerBirthParent pair) (commonBirthComponent pair) (commonBirthComponent pair)
        (registrationOrdinal (sourceInsertion pair)) (registrationOrdinal (peerInsertion pair)) **
        generationForward (generatedGenerationBijection inputs)
          (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
        activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))))
l3r40ForwardParentNecessity {name} {key} {world} {error} {value} {nameEq} {endR} {tapeL} {tapeR}
    inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case l3r40ForwardBirthNecessity inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary of
    pair => case l3r40ReadReturnedOrdinary inputs result actor cell found ordinary of
      (_ ** (peerFound, related)) => inspect pair peerFound (snd (l3r27OrdinaryStaticFields related))
  where
    0 inspect : (pair : L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
      actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp) ->
      {peer : Fiber name key value world error} ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cell) (fiberParent peer) ->
      (chosen : L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
        actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp **
        Either (renameForward (currentNameBijection (endpointRenaming inputs)) (sourceBirthParent chosen) = peerBirthParent chosen)
          (closing : L3R39ClosingParentCase nameEq (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
            tapeL tapeR actor (sourceBirthParent chosen) (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            (peerBirthParent chosen) (commonBirthComponent chosen) (commonBirthComponent chosen)
            (registrationOrdinal (sourceInsertion chosen)) (registrationOrdinal (peerInsertion chosen)) **
            generationForward (generatedGenerationBijection inputs)
              (activationParentGeneration (deletedActivation (closureAtBirth (closingL closing)))) =
            activationParentGeneration (deletedActivation (closureAtBirth (closingR closing)))))
    inspect pair {peer} peerFound endpointParents =
      case l3r39ReadNativeParents (endpointRenaming inputs)
        (l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs))) alignedL alignedR
        (sourceInsertion pair) (peerInsertion pair) (trans atSource (cong Just (sourceInsertionStamp pair)))
        (peerInsertionCurrent pair)
        (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp pair)))
          (l3r37ForwardBirthCoordinate inputs actor stamp atSource ordinary pair)) of
            native => case l3r39ParentQueryCriterion native of
              Left retained => (pair ** Left (readImage (finalOwnedL native) (finalOwnedR native) retained))
              Right (closing ** (_, needsHistory)) => (pair ** Right (closing ** needsHistory
                (replace {p = \r => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent (finalCellL native)) r}
                  (cong fiberParent (justInjective (trans (sym peerFound) (finalReadR native))))
                  (replace {p = \l => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) l (fiberParent peer)}
                    (cong fiberParent (justInjective (trans (sym found) (finalReadL native)))) endpointParents))))
      where
        0 readImage : {actualL, actualR : Parent name} ->
          actualL = ChildOf (sourceBirthParent pair) -> actualR = ChildOf (peerBirthParent pair) ->
          ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) actualL actualR ->
          renameForward (currentNameBijection (endpointRenaming inputs)) (sourceBirthParent pair) = peerBirthParent pair
        readImage Refl Refl (ChildrenRelated exact) = exact
