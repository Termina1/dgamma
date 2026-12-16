module DGamma.CP5L3R66EndpointStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget ambient, tables and lifecycle from the original endpoint
||| relation, retaining the exact original registry readbacks. No schedule.
public export
0 l3r66EndpointStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) ->
  (actor : name) ->
  L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
l3r66EndpointStatic {name} {key} {world} {error} {value} {nameEq} {endL} {endR} inputs endpoint actor =
  case endpointFiberDisposition (controlsModuloVestigial endpoint actor) of
    Left related => ordinary
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry endL)) Refl
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq}
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR)) Refl related
    Right exceptional => MkL3R41StaticDisposition (Right (Right exceptional))
  where
    0 ordinary :
      (observedL : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry endL) = observedL ->
      (observedR : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq}
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = observedR ->
      MaybeFiberRelatedBy (currentNameBijection (endpointRenaming inputs)) observedL observedR ->
      L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    ordinary Nothing absentL Nothing absentR RenamedAbsent =
      MkL3R41StaticDisposition (Right (Left (absentL, absentR)))
    ordinary _ foundL _ foundR
        (RenamedPresent (RenamedFibers {component} parentL parentR bitL bitR tableL tableR lifeL lifeR parents bits _)) =
      MkL3R41StaticDisposition
        (Left (MkFiber component parentL bitL tableL lifeL ** MkFiber component parentR bitR tableR lifeR **
          (foundL, foundR, Refl, parents, bits)))
