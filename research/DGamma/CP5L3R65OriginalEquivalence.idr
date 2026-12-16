module DGamma.CP5L3R65OriginalEquivalence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R59ExactRenamedTables
import DGamma.CP5L3R59OriginalControls
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65ExactRenamedAmbient
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact original endpoint equivalence under the same portable static
||| demand and original execution arguments as R59/R64. It is at the
||| input registration correspondence and supplied current name map.
public export
0 l3r65OriginalEquivalence :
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
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs))
l3r65OriginalEquivalence inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
    noFailureL noFailureR totalL totalR independentL independentR =
  MkSystemEquivalentByRenamingModuloVestigial
    (l3r65ExactRenamedAmbient inputs (MkL3R65Capital demand protocol alignedL alignedR disciplineL disciplineR valid empty
      quietL quietR noFailureL noFailureR totalL totalR independentL independentR))
    (l3r59ExactRenamedTables inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
      noFailureL noFailureR totalL totalR independentL independentR)
    (l3r59OriginalControls inputs demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
      noFailureL noFailureR totalL totalR independentL independentR)
