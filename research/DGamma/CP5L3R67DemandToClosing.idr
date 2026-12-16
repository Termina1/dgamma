module DGamma.CP5L3R67DemandToClosing

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R67ClosingDemand
import DGamma.CP5L3R67ClosingFromPortable
import DGamma.CP5L3R67SelectLeftBirths
import DGamma.CP5L3R67SelectRightBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity at every admitted left and right query, using the same
||| guard arguments for the R43 witness and the original R37 selection.
public export
0 l3r67DemandToClosing :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (proposed : L3R37ProposedInput inputs) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R43PortableStaticDemand inputs -> L3R67ClosingDemand inputs proposed
l3r67DemandToClosing inputs proposed alignedL alignedR demand = MkL3R67ClosingDemand
  (\actor, stamp, current, cell, found, parent, owned, ordinary => l3r67ClosingFromPortable inputs alignedL alignedR
    (l3r67SelectLeftBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
    (portableFromLeft demand actor stamp current cell found parent owned ordinary))
  (\actor, stamp, current, cell, found, parent, owned, ordinary => l3r67ClosingFromPortable inputs alignedL alignedR
    (l3r67SelectRightBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
    (portableFromRight demand actor stamp current cell found parent owned ordinary))
