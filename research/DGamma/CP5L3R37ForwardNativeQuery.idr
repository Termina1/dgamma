module DGamma.CP5L3R37ForwardNativeQuery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37FinalNativeBirth
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R37ReadRetirementAtNativeBirth
import DGamma.CP5L3R37RetirementBitsAligned
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual generated, non-vestigial forward query. At the supplied
||| raw image derive the peer lookup and two observations only: exact
||| component and retirement bit. No endpoint or parent relation is used.
public export
0 l3r37ForwardNativeQuery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37ProposedInput inputs ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  (peer : Fiber name key value world error **
    (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
     fiberComponent cell = fiberComponent peer, retired cell = retired peer))
l3r37ForwardNativeQuery {nameEq} {endR} {tapeL} {tapeR}
    inputs proposed alignedL alignedR actor stamp atSource cell found parent generated ordinary =
  inspect (birthsToRight (exactBirths proposed) actor stamp atSource cell found parent generated ordinary)
  where
    0 inspect : (pair : L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
      actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp) ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
         fiberComponent cell = fiberComponent peer, retired cell = retired peer))
    inspect pair = case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
      ((_ ** scanL), (_ ** scanR)) => case l3r37FinalNativeBirth scanL alignedL (sourceInsertion pair)
        (trans atSource (cong Just (sourceInsertionStamp pair))) of
          (actualL ** (foundL, compL, _)) => case l3r37FinalNativeBirth scanR alignedR (peerInsertion pair) (peerInsertionCurrent pair) of
            (peer ** (foundR, compR, _)) => (peer ** (foundR,
              trans (cong fiberComponent (justInjective (trans (sym found) foundL))) (trans compL (sym compR)),
              l3r37RetirementBitsAligned (stampedControls proposed)
                (l3r37ReadRetirementAtNativeBirth scanL alignedL (sourceInsertion pair)
                  (trans atSource (cong Just (sourceInsertionStamp pair))) cell found)
                (l3r37ReadRetirementAtNativeBirth scanR alignedR (peerInsertion pair) (peerInsertionCurrent pair) peer foundR)
                (image pair) (trans (cong (generationBackward (generatedGenerationBijection inputs)) (sym (image pair)))
                  (generationLeftInverse (generatedGenerationBijection inputs) (registrationGeneration (sourceInsertion pair))))))
      where
        0 image : (witnessed : L3R37ExactBirthPair nameEq tapeL tapeR
          (rightFinalGenerations (generatedRegistrationTree inputs)) actor
          (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp) ->
          generationForward (generatedGenerationBijection inputs) (registrationGeneration (sourceInsertion witnessed)) =
            registrationGeneration (peerInsertion witnessed)
        image witnessed = trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp witnessed)))
          (l3r37ForwardBirthCoordinate inputs actor stamp atSource ordinary witnessed)
