module DGamma.CP5L3R41ReturnedBilateralBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R40ForwardBirthNecessity
import DGamma.CP5L3R41BackwardBirthNecessity
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity of R37's literal bilateral birth demand at the exact input
||| map. This does not read or require the R37 global control demand.
public export
0 l3r41ReturnedBilateralBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R37BilateralBirths inputs
l3r41ReturnedBilateralBirths inputs result alignedL alignedR = MkL3R37BilateralBirths
  (l3r40ForwardBirthNecessity inputs result alignedL alignedR)
  (l3r41BackwardBirthNecessity inputs result alignedL alignedR)
