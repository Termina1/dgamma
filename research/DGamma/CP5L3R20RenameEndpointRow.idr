module DGamma.CP5L3R20RenameEndpointRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R20RenameMaybeFiber
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the exact CP3 disposition branch and historical stamps.
||| Change the raw coordinate only at the actual right registry lookup.
public export
0 l3r20RenameEndpointRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} -> {right : Transitions rightFirst rightFinal} ->
  {history : RegistrationGenerationBijection name} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq history left right} ->
  {old, new : NameBijection name} ->
  (0 forward : (actor : name) -> renameForward old actor = renameForward new actor) ->
  (actor : name) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq tree old actor ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq tree new actor
l3r20RenameEndpointRow {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {leftFinal} {rightFinal} {tree} {old} {new} forward actor row =
  MkEndpointFiberRelatedModuloVestigial
    (replace {p = cases new} (forward actor)
      (rebuild (renameForward old actor) (endpointFiberDisposition row)))
  where
    0 cases : NameBijection name -> name -> Type
    cases renaming target = Either
      (MaybeFiberRelatedBy renaming
        (lookupFiber @{nameEq} actor (registry leftFinal))
        (lookupFiber @{nameEq} target (registry rightFinal)))
      (Either
        (VestigialEndpointGeneration name key world error value nameEq keyEq
          (leftFinalGenerations tree) (leftDeletedGenerations tree) actor leftFinal,
         lookupFiber @{nameEq} target (registry rightFinal) = Nothing)
        (Either
          (lookupFiber @{nameEq} actor (registry leftFinal) = Nothing,
           VestigialEndpointGeneration name key world error value nameEq keyEq
             (rightFinalGenerations tree) (rightDeletedGenerations tree) target rightFinal)
          (VestigialEndpointGeneration name key world error value nameEq keyEq
             (leftFinalGenerations tree) (leftDeletedGenerations tree) actor leftFinal,
           VestigialEndpointGeneration name key world error value nameEq keyEq
             (rightFinalGenerations tree) (rightDeletedGenerations tree) target rightFinal)))

    0 rebuild : (target : name) -> cases old target -> cases new target
    rebuild _ (Left presentOrAbsent) = Left (l3r20RenameMaybeFiber forward presentOrAbsent)
    rebuild _ (Right mismatch) = Right mismatch
