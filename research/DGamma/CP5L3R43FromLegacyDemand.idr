module DGamma.CP5L3R43FromLegacyDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41GeneratedStaticDemand
import DGamma.CP5L3R43FromLegacyCriterion
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the forward conversion over the same two ordinary query domains.
public export
0 l3r43FromLegacyDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R41GeneratedStaticDemand inputs -> L3R43PortableStaticDemand inputs
l3r43FromLegacyDemand inputs alignedL alignedR demand = MkL3R43PortableStaticDemand
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    l3r43FromLegacyCriterion inputs alignedL alignedR (generatedFromLeft demand actor stamp current cell found parent owned ordinary))
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    l3r43FromLegacyCriterion inputs alignedL alignedR (generatedFromRight demand actor stamp current cell found parent owned ordinary))
