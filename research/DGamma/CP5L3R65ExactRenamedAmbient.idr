module DGamma.CP5L3R65ExactRenamedAmbient

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65OriginalProjectedCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The original world states themselves, not just two intermediate
||| projected cuts, satisfy the exact ambient field.
public export
0 l3r65ExactRenamedAmbient :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) -> L3R65Capital inputs ->
  worldState endL = worldState endR
l3r65ExactRenamedAmbient inputs cap = cutAmbient (l3r65OriginalProjectedCut inputs cap)
