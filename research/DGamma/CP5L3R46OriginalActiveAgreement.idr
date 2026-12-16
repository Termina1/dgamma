module DGamma.CP5L3R46OriginalActiveAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R46OriginalSupportAgreement
import DGamma.CP5L3R46ReachedSupportActive
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce all-name Active membership agreement on the original endpoints
||| from the original CP3 execution capital and R43 portable static demand.
||| No endpoint lifecycle agreement, A9, or selected/canonical tape is used.
public export
0 l3r46OriginalActiveAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R43PortableStaticDemand inputs ->
  (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  (actor : name) ->
  supportedActiveAt @{nameEq} actor endL =
  supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
l3r46OriginalActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR actor =
  trans (sym (l3r46ReachedSupportActive nameEq keyEq protocol endL
    (MkReachedFromEmpty initial tapeL alignedL empty wellFormed) disciplineL quietL noFailureL totalL actor))
    (trans (l3r46OriginalSupportAgreement inputs (l3r43PortableAllNameStatic inputs empty alignedL alignedR demand)
      protocol alignedR disciplineR wellFormed empty actor)
      (l3r46ReachedSupportActive nameEq keyEq protocol endR
        (MkReachedFromEmpty initial tapeR alignedR empty wellFormed) disciplineR quietR noFailureR totalR
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor)))
