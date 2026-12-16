module DGamma.CP5L3R67PointwiseResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R66PointwiseResult
import DGamma.CP5L3R66ResultFactors
import DGamma.CP5L3R67PortableClosingIff
import DGamma.CP5L3R67ResultFactors
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the exact R37 fixed target at each actual input. No schedule
||| is produced without a supplied result or factors. Assembly uses R66
||| (and thus R65) at the input tree; factoring allows any returned tree.
public export
l3r67PointwiseResult :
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
  (0 proposed : L3R37ProposedInput inputs) ->
  ( ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
      (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
      L3R67ResultFactors protocol inputs proposed
  , L3R67ResultFactors protocol inputs proposed ->
      ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
        (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) )
l3r67PointwiseResult nameEq keyEq protocol initial endL endR tapeL tapeR alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs proposed =
  case l3r66PointwiseResult nameEq keyEq protocol initial endL endR tapeL tapeR alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR independentL independentR inputs of
      (factor, assemble) =>
        ( \result => case factor result of
            MkL3R66ResultFactors scheduleL scheduleR portable => MkL3R67ResultFactors scheduleL scheduleR
              (fst (l3r67PortableClosingIff inputs proposed alignedL alignedR) portable)
        , \(MkL3R67ResultFactors scheduleL scheduleR closing) => assemble (MkL3R66ResultFactors scheduleL scheduleR
            (snd (l3r67PortableClosingIff inputs proposed alignedL alignedR) closing)) )
