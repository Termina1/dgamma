module DGamma.CP5L3R66EndpointDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45PortableFromAllNameStatic
import DGamma.CP5L3R66EndpointStatic
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at the input tree from the original endpoint relation itself.
||| No schedule, replay, empty-origin or independence assumption is needed
||| in this direction; R45 reads the static consequences of its controls.
public export
0 l3r66EndpointDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs)) ->
  L3R43PortableStaticDemand inputs
l3r66EndpointDemand inputs alignedL alignedR endpoint =
  l3r45PortableFromAllNameStatic inputs alignedL alignedR (l3r66EndpointStatic inputs endpoint)
