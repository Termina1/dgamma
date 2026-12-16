module DGamma.CP5L3R40ReadReturnedOrdinary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R40ResultVestigialAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at the supplied fixed raw image. Only the input's tree and
||| map index the query; the ordinary relation comes from the literal
||| returned endpoint. No birth premise, alignment, or A9 is needed here.
public export
0 l3r40ReadReturnedOrdinary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (result : ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))) ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  (peer : Fiber name key value world error **
    (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
     FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cell peer))
l3r40ReadReturnedOrdinary {name} {key} {world} {error} {value} {nameEq} {endR} inputs result actor cell found ordinary =
  case endpointFiberDisposition (controlsModuloVestigial (finalEndpointsEquivalent result) actor) of
    Left related => readPeer
      (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR)) Refl
      (replace {p = \seen => MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs)) seen
        (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR))} found related)
    Right (Left (vestigial, _)) => void (ordinary (snd (l3r40ResultVestigialAgreement inputs result actor) vestigial))
    Right (Right (Left (absent, _))) => void (nothingIsNotJust (trans (sym absent) found))
    Right (Right (Right (vestigial, _))) => void (ordinary (snd (l3r40ResultVestigialAgreement inputs result actor) vestigial))
  where
    0 readPeer : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = observed ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs)) (Just cell) observed ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just peer,
         FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cell peer))
    readPeer (Just peer) readback (RenamedPresent related) = (peer ** (readback, related))
