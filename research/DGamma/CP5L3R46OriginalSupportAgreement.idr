module DGamma.CP5L3R46OriginalSupportAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP4SupportSolution
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46TransportSolution
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize transported solutions to actual support membership. Uniqueness
||| on the right is recovered from the original aligned disciplined tape.
||| Left quietness and either order of the computed support lists are unused.
public export
0 l3r46OriginalSupportAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  (actor : name) ->
  isSupported @{nameEq} @{keyEq} actor endL =
  isSupported @{nameEq} @{keyEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
l3r46OriginalSupportAgreement inputs allNames protocol alignedR disciplinedR wellFormed empty actor =
  trans (sym (cong (\at => isSupported @{nameEq} @{keyEq} at endL)
    (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) actor)))
    (uniqueSupportSolution
      (supportWellFoundedUnderDiscipline nameEq keyEq protocol endR
        (MkReachedFromEmpty initial tapeR alignedR empty wellFormed) disciplinedR
        (disciplinedEndpointPrecedenceAcyclic protocol nameEq keyEq endR
          (MkReachedFromEmpty initial tapeR alignedR empty wellFormed) disciplinedR))
      (\at => isSupported @{nameEq} @{keyEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) at) endL)
      (l3r46TransportSolution inputs allNames (\at => isSupported @{nameEq} @{keyEq} at endL)
        (supportSetIsSolution nameEq keyEq endL))
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
