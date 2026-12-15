module DGamma.CP5L3R26ReadResidentEndpointControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25RejectVestigial
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the endpoint's actual control disposition at this resident
||| retained child. Two actual reads exclude absence and either asymmetric
||| exception, and the precise non-discarded stamp excludes two vestigials.
public export
0 l3r26ReadResidentEndpointControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  {raw : NameBijection name} -> {childL : name} ->
  (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} childL (leftFinalGenerations registrations) = Just stamp ->
  Not (Elem stamp (leftDeletedGenerations registrations)) ->
  (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} childL (registry finalL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward raw childL) (registry finalR) = Just cellR ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations raw childL ->
  FiberRelatedBy raw cellL cellR
l3r26ReadResidentEndpointControl {nameEq} {raw} {childL} {finalL} {finalR}
  stamp stamped notDiscarded cellL cellR foundL foundR controls =
    case endpointFiberDisposition controls of
      Left ordinary => onlyPresent
        (replace {p = \observed => MaybeFiberRelatedBy raw (Just cellL) observed} foundR
          (replace {p = \observed => MaybeFiberRelatedBy raw observed
            (lookupFiber @{nameEq} (renameForward raw childL) (registry finalR))} foundL ordinary))
      Right (Left (_, absentR)) => void (nothingIsNotJust (trans (sym absentR) foundR))
      Right (Right (Left (absentL, _))) => void (nothingIsNotJust (trans (sym absentL) foundL))
      Right (Right (Right (vestigialL, _))) => void (l3r25RejectVestigial stamped notDiscarded vestigialL)
  where
    0 onlyPresent : MaybeFiberRelatedBy raw (Just cellL) (Just cellR) -> FiberRelatedBy raw cellL cellR
    onlyPresent (RenamedPresent related) = related
