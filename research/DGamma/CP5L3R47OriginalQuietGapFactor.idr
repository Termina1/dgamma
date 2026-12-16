module DGamma.CP5L3R47OriginalQuietGapFactor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45OrdinaryQuietGap
import DGamma.CP5L3R45QuietLifeFields
import DGamma.CP5L3R46OriginalTargetPresence
import DGamma.CP5L3R47OrdinaryAccumulatorField
import DGamma.CP5L3R47OrdinaryTargetProviderField
import DGamma.CP5L3R47OriginalTargetProviderField
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| On a literal mapped ordinary pair, the R45 gap is equivalent to its
||| exact guarded accumulator field alone. This is a factorization, not
||| an inhabitant of that field or of the R45 gap without it.
public export
0 l3r47OriginalQuietGapFactor :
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
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (registry endR) = Just cellR ->
  retired cellL = retired cellR -> (sameComponent : fiberComponent cellL = fiberComponent cellR) ->
  ( L3R47OrdinaryAccumulatorField cellL cellR sameComponent ->
      L3R45OrdinaryQuietGap nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR cellL cellR sameComponent,
    L3R45OrdinaryQuietGap nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR cellL cellR sameComponent ->
      L3R47OrdinaryAccumulatorField cellL cellR sameComponent )
l3r47OriginalQuietGapFactor inputs demand protocol alignedL alignedR disciplineL disciplineR
    wellFormed empty quietL quietR noFailureL noFailureR totalL totalR actor
    cellL@(MkFiber _ _ _ _ _) cellR@(MkFiber _ _ _ _ _) foundL foundR bits Refl =
  ( \undoField => MkL3R45QuietLifeFields
      (l3r46OriginalTargetPresence inputs demand protocol alignedL alignedR disciplineL disciplineR
        wellFormed empty quietL quietR noFailureL noFailureR totalL totalR actor cellL cellR foundL foundR)
      (l3r47OriginalTargetProviderField inputs demand protocol alignedL alignedR disciplineL disciplineR
        wellFormed empty quietL quietR noFailureL noFailureR totalL totalR cellL cellR bits Refl)
      undoField,
    \fields => activeAccumulatorAgreement fields )
