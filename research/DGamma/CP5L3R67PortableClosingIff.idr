module DGamma.CP5L3R67PortableClosingIff

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R67ClosingDemand
import DGamma.CP5L3R67DemandFromClosing
import DGamma.CP5L3R67DemandToClosing
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At an actual R37 input and the original alignments, portable demand
||| is equivalent to the exact both-closing parent residual. Neither is
||| asserted from the R37 input alone.
public export
0 l3r67PortableClosingIff :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (proposed : L3R37ProposedInput inputs) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  ( L3R43PortableStaticDemand inputs -> L3R67ClosingDemand inputs proposed
  , L3R67ClosingDemand inputs proposed -> L3R43PortableStaticDemand inputs )
l3r67PortableClosingIff inputs proposed alignedL alignedR =
  ( l3r67DemandToClosing inputs proposed alignedL alignedR
  , l3r67DemandFromClosing inputs proposed alignedL alignedR )
