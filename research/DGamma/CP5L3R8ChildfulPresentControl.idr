module DGamma.CP5L3R8ChildfulPresentControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R4ChildExcludesVestigial
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A present pair with an actual original left child must be ordinary.
||| Neither parent needs to have been classified as a canonical withdrawal.
export
0 l3r8ChildfulPresentControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {mapping : RegistrationGenerationBijection name} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  {renaming : NameBijection name} ->
  (actor, child : name) -> (lf, rf, childFiber : Fiber name key value world error) ->
  (0 foundL : lookupFiber @{nameEq} actor (registry leftEnd) = Just lf) ->
  (0 foundR : lookupFiber @{nameEq} (renameForward renaming actor) (registry rightEnd) = Just rf) ->
  (0 foundChild : lookupFiber @{nameEq} child (registry leftEnd) = Just childFiber) ->
  (0 ownsChild : fiberParent childFiber = ChildOf actor) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations renaming actor ->
  FiberRelatedBy renaming lf rf
l3r8ChildfulPresentControl {nameEq} {keyEq} {renaming} actor child lf rf childFiber foundL foundR foundChild ownsChild
  (MkEndpointFiberRelatedModuloVestigial disposition) =
  case disposition of
    Left regular => case replace {p = \rows => MaybeFiberRelatedBy renaming (fst rows) (snd rows)}
      (cong2 (,) foundL foundR) regular of
        RenamedPresent relation => relation
    Right (Left (_, absentR)) => case trans (sym absentR) foundR of Refl impossible
    Right (Right (Left (absentL, _))) => case trans (sym absentL) foundL of Refl impossible
    Right (Right (Right (vestige, _))) =>
      void (l3r4ChildExcludesVestigial nameEq keyEq actor child childFiber foundChild ownsChild vestige)
