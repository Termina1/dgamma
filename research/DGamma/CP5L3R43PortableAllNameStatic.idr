module DGamma.CP5L3R43PortableAllNameStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R42AllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R43ToLegacyDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Transfer R42's exact static disposition, including its derived root
||| rows from the empty registry. Not a lifecycle or whole-result theorem.
public export
0 l3r43PortableAllNameStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R43PortableStaticDemand inputs -> (selected : name) ->
  L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected)
l3r43PortableAllNameStatic inputs empty alignedL alignedR demand selected =
  l3r42AllNameStatic inputs empty alignedL alignedR (l3r43ToLegacyDemand inputs alignedL alignedR demand) selected
