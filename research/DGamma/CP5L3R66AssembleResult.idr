module DGamma.CP5L3R66AssembleResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R65OriginalEquivalence
import DGamma.CP5L3R66ResultFactors
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the two supplied schedules, the input tree and its own endpoint
||| renaming. Only the three erased endpoint fields come from R65.
public export
l3r66AssembleResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (initial, endL, endR : SystemState name key value world error) ->
  (tapeL : Transitions initial endL) -> (tapeR : Transitions initial endR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL ->
  RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} initial = True ->
  bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} endL = True ->
  quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True ->
  noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL ->
  TraceComponentsTotal nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R66ResultFactors protocol inputs ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs))
l3r66AssembleResult {name} {key} {world} {error} {value} nameEq keyEq protocol initial endL endR tapeL tapeR
    alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR independentL independentR inputs factors =
  MkConfluenceResult (leftSchedule factors) (rightSchedule factors) (generatedRegistrationTree inputs)
    (endpointRenaming inputs)
    (MkSystemEquivalentByRenamingModuloVestigial
      (exactRenamedAmbient original) (exactRenamedTables original) (controlsModuloVestigial original))
  where
    0 original : SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs))
    original = l3r65OriginalEquivalence inputs (portableDemand factors) protocol alignedL alignedR
      disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR
