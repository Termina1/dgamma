module DGamma.CP5L3R43ReturnedPortableDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41ReturnedStaticDemand
import DGamma.CP5L3R43FromLegacyDemand
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity from a supplied actual CP3 result at these exact input maps.
||| The result is not constructed here.
public export
0 l3r43ReturnedPortableDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R43PortableStaticDemand inputs
l3r43ReturnedPortableDemand inputs result alignedL alignedR =
  l3r43FromLegacyDemand inputs alignedL alignedR (l3r41ReturnedStaticDemand inputs result alignedL alignedR)
