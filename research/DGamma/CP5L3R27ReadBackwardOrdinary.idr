module DGamma.CP5L3R27ReadBackwardOrdinary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the right query at the chosen preimage. CP3 stores controls in
||| forward orientation only; the chosen inverse transports the actual
||| right lookup and the vestigial rejection at this point.
public export
0 l3r27ReadBackwardOrdinary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  {raw : NameBijection name} -> (actor : name) ->
  (row : L3R18ClosingRow nameEq (rightFinalGenerations registrations) (rightDeletedGenerations registrations) finalR actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations registrations) (rightDeletedGenerations registrations) actor finalR) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations raw (renameBackward raw actor) ->
  (peer : Fiber name key value world error **
    (lookupFiber @{nameEq} (renameBackward raw actor) (registry finalL) = Just peer,
     FiberRelatedBy raw peer (cell row)))
l3r27ReadBackwardOrdinary {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {registrations} {raw} {finalL} {finalR} actor row rejects controls =
  case endpointFiberDisposition controls of
    Left ordinary => readPresent (lookupFiber @{nameEq} (renameBackward raw actor) (registry finalL)) Refl
      (replace {p = \seen => MaybeFiberRelatedBy raw
        (lookupFiber @{nameEq} (renameBackward raw actor) (registry finalL)) seen} (trans (cong readRight (renameRightInverse raw actor)) (present row)) ordinary)
    Right (Left (_, absent)) => void (nothingIsNotJust
      (trans (sym absent) (trans (cong readRight (renameRightInverse raw actor)) (present row))))
    Right (Right (Left (_, vestigial))) => void (rejects (replace {p = vestigialAt} (renameRightInverse raw actor) vestigial))
    Right (Right (Right (_, vestigial))) => void (rejects (replace {p = vestigialAt} (renameRightInverse raw actor) vestigial))
  where
    0 readRight : name -> Maybe (Fiber name key value world error)
    readRight at = lookupFiber @{nameEq} at (registry finalR)

    0 vestigialAt : name -> Type
    vestigialAt at = VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations registrations) (rightDeletedGenerations registrations) at finalR

    0 readPresent : (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} (renameBackward raw actor) (registry finalL) = seen ->
      MaybeFiberRelatedBy raw seen (Just (cell row)) ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameBackward raw actor) (registry finalL) = Just peer,
         FiberRelatedBy raw peer (cell row)))
    readPresent (Just peer) found (RenamedPresent related) = (peer ** (found, related))
