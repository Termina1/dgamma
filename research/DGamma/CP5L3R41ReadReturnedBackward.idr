module DGamma.CP5L3R41ReadReturnedBackward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41RightVestigialAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read CP3's forward-indexed endpoint at the exact raw preimage.
||| Transport the actual right read and rule out the exceptions there;
||| neither an inverse endpoint theorem nor equality of the trees is assumed.
public export
0 l3r41ReadReturnedBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (result : ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  (peer : Fiber name key value world error **
    (lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = Just peer,
     FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) peer cell))
l3r41ReadReturnedBackward {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR} inputs result actor cell found ordinary =
  case endpointFiberDisposition (controlsModuloVestigial (finalEndpointsEquivalent result)
    (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)) of
    Left related => readPeer
      (lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL)) Refl
      (replace {p = \seen => MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs))
        (lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL)) seen}
        atImage related)
    Right (Left (_, absent)) => void (nothingIsNotJust (trans (sym absent) atImage))
    Right (Right (Left (_, vestigial))) => reject vestigial
    Right (Right (Right (_, vestigial))) => reject vestigial
  where
    0 readRight : name -> Maybe (Fiber name key value world error)
    readRight at = lookupFiber @{nameEq} at (registry endR)

    0 atImage : readRight (renameForward (currentNameBijection (endpointRenaming inputs))
      (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)) = Just cell
    atImage = trans (cong readRight (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor)) found

    0 vestigialAt : name -> Type
    vestigialAt at = VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations (finalRegistrationCorrespondence result))
      (rightDeletedGenerations (finalRegistrationCorrespondence result)) at endR

    0 reject : {0 a : Type} -> vestigialAt (renameForward (currentNameBijection (endpointRenaming inputs))
      (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)) -> a
    reject exception = void (ordinary (snd (l3r41RightVestigialAgreement inputs result actor)
      (replace {p = vestigialAt} (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor) exception)))

    0 readPeer : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = observed ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs)) observed (Just cell) ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (registry endL) = Just peer,
         FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) peer cell))
    readPeer (Just peer) readback (RenamedPresent related) = (peer ** (readback, related))
