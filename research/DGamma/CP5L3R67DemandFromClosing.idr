module DGamma.CP5L3R67DemandFromClosing

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R67ClosingDemand
import DGamma.CP5L3R67PortableFromClosing
import DGamma.CP5L3R67SelectLeftBirths
import DGamma.CP5L3R67SelectRightBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Sufficiency at every admitted left and right query, with both Retire
||| implications supplied by the unchanged R37 input's stamped controls.
public export
0 l3r67DemandFromClosing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (proposed : L3R37ProposedInput inputs) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R67ClosingDemand inputs proposed -> L3R43PortableStaticDemand inputs
l3r67DemandFromClosing inputs proposed alignedL alignedR demand = MkL3R43PortableStaticDemand
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    l3r67PortableFromClosing inputs (stampedControls proposed) alignedL alignedR
      (l3r67SelectLeftBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
      (closingFromLeft demand actor stamp current cell found parent owned ordinary))
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    l3r67PortableFromClosing inputs (stampedControls proposed) alignedL alignedR
      (l3r67SelectRightBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
      (closingFromRight demand actor stamp current cell found parent owned ordinary))
