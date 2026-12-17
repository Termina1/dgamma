module DGamma.CP5L3R59OriginalControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R59OriginalOrdinaryFiber
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| All-name controls at the original input registration correspondence
||| and its supplied current bijection. The inert arms are carried as
||| certified, not turned into equality of the vestigial components.
public export
0 l3r59OriginalControls :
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
  (actor : name) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) actor
l3r59OriginalControls inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
    quietL quietR noFailureL noFailureR totalL totalR independentL independentR actor =
  case staticDisposition (l3r43PortableAllNameStatic inputs empty alignedL alignedR demand actor) of
    Left (cellL ** cellR ** (foundL, foundR, componentEq, parents, bits)) =>
      MkEndpointFiberRelatedModuloVestigial (Left
        (rewrite foundL in rewrite foundR in RenamedPresent
          (l3r59OriginalOrdinaryFiber inputs demand protocol alignedL alignedR disciplineL disciplineR wellFormed empty
            quietL quietR noFailureL noFailureR totalL totalR independentL independentR
            actor cellL cellR foundL foundR componentEq parents bits)))
    Right (Left (absentL, absentR)) =>
      MkEndpointFiberRelatedModuloVestigial (Left (rewrite absentL in rewrite absentR in RenamedAbsent))
    Right (Right exceptional) => MkEndpointFiberRelatedModuloVestigial (Right exceptional)
