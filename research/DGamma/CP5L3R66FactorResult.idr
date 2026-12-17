module DGamma.CP5L3R66FactorResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43ReturnedPortableDemand
import DGamma.CP5L3R66ResultFactors
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the schedules and demand from any actual returned result at
||| the fixed maps. Neither its returned tree nor its endpoint witness is
||| required to equal the corresponding input field.
public export
l3r66FactorResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (0 alignedL : AlignedTransitions name key world error value nameEq keyEq tapeL) ->
  (0 alignedR : AlignedTransitions name key world error value nameEq keyEq tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  L3R66ResultFactors protocol inputs
l3r66FactorResult inputs alignedL alignedR result =
  MkL3R66ResultFactors (leftCanonical result) (rightCanonical result)
    (l3r43ReturnedPortableDemand inputs result alignedL alignedR)
