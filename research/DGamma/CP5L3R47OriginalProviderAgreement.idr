module DGamma.CP5L3R47OriginalProviderAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R46OriginalActiveAgreement
import DGamma.CP5L3R47ProviderBackward
import DGamma.CP5L3R47ProviderForward
import DGamma.CP5L3R47ProviderSelectionEquality
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original quiet tapes, selection of an actual provider commutes
||| with the supplied raw map at every key, including a failed scan.
public export
0 l3r47OriginalProviderAgreement :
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
  (wanted : key) ->
  map (renameForward (currentNameBijection (endpointRenaming inputs)))
    (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endL)) =
    providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endR)
l3r47OriginalProviderAgreement {value} {world} {error} {nameEq} {keyEq} inputs demand protocol alignedL alignedR disciplineL disciplineR
    wellFormed empty quietL quietR noFailureL noFailureR totalL totalR wanted =
  l3r47ProviderSelectionEquality (currentNameBijection (endpointRenaming inputs))
    (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endL))
    (providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endR))
    (l3r47ProviderForward inputs (l3r43PortableAllNameStatic inputs empty alignedL alignedR demand)
      (l3r46OriginalActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
        quietL quietR noFailureL noFailureR totalL totalR)
      (MkReachedFromEmpty initial tapeR alignedR empty wellFormed) totalR wanted)
    (l3r47ProviderBackward inputs (l3r43PortableAllNameStatic inputs empty alignedL alignedR demand)
      (l3r46OriginalActiveAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
        quietL quietR noFailureL noFailureR totalL totalR)
      (MkReachedFromEmpty initial tapeL alignedL empty wellFormed) totalL wanted)
