module DGamma.CP5L3R41ReturnedStaticDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41BackwardCriterionNecessity
import DGamma.CP5L3R41ForwardCriterionNecessity
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R41GeneratedStaticDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity of all queried-generated criteria for the actual result.
||| Not a producer of the result or a sufficiency claim for it.
public export
0 l3r41ReturnedStaticDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R41GeneratedStaticDemand inputs
l3r41ReturnedStaticDemand inputs result alignedL alignedR = MkL3R41GeneratedStaticDemand
  (l3r41ForwardCriterionNecessity inputs result alignedL alignedR)
  (l3r41BackwardCriterionNecessity inputs result alignedL alignedR)
