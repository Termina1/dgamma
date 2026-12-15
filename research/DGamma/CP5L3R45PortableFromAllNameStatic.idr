module DGamma.CP5L3R45PortableFromAllNameStatic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45BackwardStaticBirths
import DGamma.CP5L3R45ForwardStaticBirths
import DGamma.CP5L3R45PortableAtStaticBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity of portable demand from all-name static disposition alone
||| on aligned common-origin originals at the supplied maps. Not a CP3
||| result consumer; no empty-registry premise is needed in this direction.
public export
0 l3r45PortableFromAllNameStatic :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  ((selected : name) -> L3R41StaticDisposition inputs selected
    (renameForward (currentNameBijection (endpointRenaming inputs)) selected)) ->
  L3R43PortableStaticDemand inputs
l3r45PortableFromAllNameStatic inputs alignedL alignedR allNames = MkL3R43PortableStaticDemand
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    case l3r45ForwardStaticBirths inputs alignedL alignedR actor stamp current cell found parent owned ordinary (allNames actor) of
      (_ ** births) => l3r45PortableAtStaticBirths inputs alignedL alignedR births)
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    case l3r45BackwardStaticBirths inputs alignedL alignedR actor stamp current cell found parent owned ordinary allNames of
      (_ ** births) => l3r45PortableAtStaticBirths inputs alignedL alignedR births)
