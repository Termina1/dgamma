module DGamma.CP5L3R66ReturnedMapLowerBound

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R43ReturnedPortableDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lower bound on any producer returning a CP3 result at accepted maps
||| on the fixed originals: the demand is at the returned choice of maps,
||| not at an unrelated candidate. Pairing a fixed-map result with its
||| given inputs is the special case. This is a consumer, not a repair.
public export
0 l3r66ReturnedMapLowerBound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (returned : (chosenInputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR **
    ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
      (generatedGenerationBijection chosenInputs) (currentNameBijection (endpointRenaming chosenInputs)))) ->
  L3R43PortableStaticDemand (DPair.fst returned)
l3r66ReturnedMapLowerBound alignedL alignedR (chosenInputs ** result) =
  l3r43ReturnedPortableDemand chosenInputs result alignedL alignedR
