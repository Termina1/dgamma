module DGamma.CP5L3R47OriginalTargetProviderField

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R47OrdinaryTargetProviderField
import DGamma.CP5L3R47OriginalProviderAgreement
import DGamma.CP5L3R47TargetViewAgreement
import DGamma.CP5L3R47ViewRelatedAtHits
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce R45's guarded target provider field on the actual original
||| registries at a same-component, same-retirement pair. Neither a view
||| relation, paired table values nor any accumulator relation is input.
public export
0 l3r47OriginalTargetProviderField :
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
  (cellL, cellR : Fiber name key value world error) ->
  retired cellL = retired cellR -> (sameComponent : fiberComponent cellL = fiberComponent cellR) ->
  L3R47OrdinaryTargetProviderField nameEq keyEq (currentNameBijection (endpointRenaming inputs))
    endL endR cellL cellR sameComponent
l3r47OriginalTargetProviderField {nameEq} {keyEq} inputs demand protocol alignedL alignedR disciplineL disciplineR
    wellFormed empty quietL quietR noFailureL noFailureR totalL totalR
    (MkFiber component parentL retiring tableL lifeL) (MkFiber _ parentR _ tableR lifeR) Refl Refl =
  l3r47ViewRelatedAtHits (currentNameBijection (endpointRenaming inputs))
    (l3r47TargetViewAgreement nameEq keyEq (currentNameBijection (endpointRenaming inputs))
      (registry endL) (registry endR)
      (l3r47OriginalProviderAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR
        wellFormed empty quietL quietR noFailureL noFailureR totalL totalR)
      component parentL parentR retiring tableL tableR lifeL lifeR)
