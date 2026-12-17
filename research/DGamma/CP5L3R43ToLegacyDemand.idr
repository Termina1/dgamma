module DGamma.CP5L3R43ToLegacyDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41GeneratedStaticDemand
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R43ToLegacyCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the reverse conversion over the same two ordinary query domains.
public export
0 l3r43ToLegacyDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R43PortableStaticDemand inputs -> L3R41GeneratedStaticDemand inputs
l3r43ToLegacyDemand inputs alignedL alignedR demand = MkL3R41GeneratedStaticDemand
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    l3r43ToLegacyCriterion inputs alignedL alignedR (portableFromLeft demand actor stamp current cell found parent owned ordinary))
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    l3r43ToLegacyCriterion inputs alignedL alignedR (portableFromRight demand actor stamp current cell found parent owned ordinary))
