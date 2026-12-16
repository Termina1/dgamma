module DGamma.CP5L3R66PointwiseResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R66AssembleResult
import DGamma.CP5L3R66FactorResult
import DGamma.CP5L3R66ResultFactors
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Pointwise iff over the unchanged CP3 telescope. The conversions are
||| executable and preserve actual schedule values as data; they are not
||| inverse laws on returned correspondence trees or endpoint witnesses.
public export
l3r66PointwiseResult :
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
  ( ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
      (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
      L3R66ResultFactors protocol inputs
  , L3R66ResultFactors protocol inputs ->
      ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
        (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) )
l3r66PointwiseResult nameEq keyEq protocol initial endL endR tapeL tapeR alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs =
  ( l3r66FactorResult inputs alignedL alignedR
  , l3r66AssembleResult nameEq keyEq protocol initial endL endR tapeL tapeR alignedL alignedR disciplineL disciplineR
      valid empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs )
