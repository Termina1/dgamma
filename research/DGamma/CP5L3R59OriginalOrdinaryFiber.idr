module DGamma.CP5L3R59OriginalOrdinaryFiber

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45OrdinaryQuietEquivalence
import DGamma.CP5L3R47OriginalQuietGapFactor
import DGamma.CP5L3R59OriginalGuardedAccumulator
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate an ordinary pair at its two original lookups. The static
||| fields select the pair; the lifecycle comparison is derived.
public export
0 l3r59OriginalOrdinaryFiber :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL -> TraceIndependent name key world error value keyEq tapeR ->
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    (registry endR) = Just cellR ->
  (componentEq : fiberComponent cellL = fiberComponent cellR) ->
  ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR) ->
  retired cellL = retired cellR ->
  FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR
l3r59OriginalOrdinaryFiber inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor cellL cellR foundL foundR
    componentEq parents bits =
  fst (l3r45OrdinaryQuietEquivalence inputs quietL noFailureL quietR noFailureR actor
    cellL foundL cellR foundR componentEq parents bits)
    (fst (l3r47OriginalQuietGapFactor inputs demand protocol alignedL alignedR disciplineL disciplineR
      wellFormed empty quietL quietR noFailureL noFailureR totalL totalR actor cellL cellR foundL foundR bits componentEq)
      (l3r59OriginalGuardedAccumulator inputs demand protocol alignedL alignedR disciplineL disciplineR
        wellFormed empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR
        actor cellL cellR foundL foundR componentEq))
