module DGamma.CP5L3R45PortableStaticEquivalence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45PortableFromAllNameStatic
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact lower bound for all-name STATIC disposition on aligned originals
||| from the common empty registry at the fixed CP3 inputs. This equivalence
||| is not a fieldwise minimality or a claim about full endpoints or results.
public export
0 l3r45PortableStaticEquivalence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> bindings (registry initial) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  ( L3R43PortableStaticDemand inputs -> (selected : name) ->
      L3R41StaticDisposition inputs selected (renameForward (currentNameBijection (endpointRenaming inputs)) selected),
    ((selected : name) -> L3R41StaticDisposition inputs selected
      (renameForward (currentNameBijection (endpointRenaming inputs)) selected)) -> L3R43PortableStaticDemand inputs )
l3r45PortableStaticEquivalence inputs empty alignedL alignedR =
  (l3r43PortableAllNameStatic inputs empty alignedL alignedR, l3r45PortableFromAllNameStatic inputs alignedL alignedR)
