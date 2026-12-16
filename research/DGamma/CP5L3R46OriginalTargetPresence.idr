module DGamma.CP5L3R46OriginalTargetPresence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R46ActiveAtTarget
import DGamma.CP5L3R46OriginalActiveAgreement
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the phase/target-presence field of R45 at a present pair on the
||| exact raw map. This does not identify the provider names within a target
||| or compare the Active accumulators on arbitrary local inputs.
public export
0 l3r46OriginalTargetPresence :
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
  (actor : name) -> (left, right : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just left ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just right ->
  isJust (targetFiber @{nameEq} @{keyEq} left (registry endL)) =
  isJust (targetFiber @{nameEq} @{keyEq} right (registry endR))
l3r46OriginalTargetPresence inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR actor left right foundL foundR =
  trans (sym (l3r46ActiveAtTarget nameEq keyEq endL quietL noFailureL actor left foundL))
    (trans (l3r46OriginalActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
      quietL quietR noFailureL noFailureR totalL totalR actor)
      (l3r46ActiveAtTarget nameEq keyEq endR quietR noFailureR
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) right foundR))
