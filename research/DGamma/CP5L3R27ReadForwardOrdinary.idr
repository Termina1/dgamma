module DGamma.CP5L3R27ReadForwardOrdinary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual chosen forward control of a non-vestigial closing row
||| has a present ordinary peer. The peer is read from the registry, not
||| selected from the discarded stamps or from the historical map.
public export
0 l3r27ReadForwardOrdinary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  {raw : NameBijection name} -> {actor : name} ->
  (row : L3R18ClosingRow nameEq (leftFinalGenerations registrations) (leftDeletedGenerations registrations) finalL actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations registrations) (leftDeletedGenerations registrations) actor finalL) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations raw actor ->
  (peer : Fiber name key value world error **
    (lookupFiber @{nameEq} (renameForward raw actor) (registry finalR) = Just peer,
     FiberRelatedBy raw (cell row) peer))
l3r27ReadForwardOrdinary {name} {key} {world} {error} {value} {nameEq} {raw} {actor} {finalR} row rejects controls =
  case endpointFiberDisposition controls of
    Left ordinary => readPresent (lookupFiber @{nameEq} (renameForward raw actor) (registry finalR)) Refl
      (replace {p = \seen => MaybeFiberRelatedBy raw seen
        (lookupFiber @{nameEq} (renameForward raw actor) (registry finalR))} (present row) ordinary)
    Right (Left (vestigial, _)) => void (rejects vestigial)
    Right (Right (Left (absent, _))) => void (nothingIsNotJust (trans (sym absent) (present row)))
    Right (Right (Right (vestigial, _))) => void (rejects vestigial)
  where
    0 readPresent : (seen : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} (renameForward raw actor) (registry finalR) = seen ->
      MaybeFiberRelatedBy raw (Just (cell row)) seen ->
      (peer : Fiber name key value world error **
        (lookupFiber @{nameEq} (renameForward raw actor) (registry finalR) = Just peer,
         FiberRelatedBy raw (cell row) peer))
    readPresent (Just peer) found (RenamedPresent related) = (peer ** (found, related))
