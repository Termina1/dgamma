module DGamma.CP5L3R37ForgetOrderedInput

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ForgetA9
import DGamma.CP5L3R37ProposedInput
import Decidable.Equality

%default total
%unbound_implicits off

||| Comparison holding the exact birth requirement fixed. Ordered A9
||| supplies only the controls; it cannot supply the birth requirement.
public export
0 l3r37ForgetOrderedInput :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  L3R37BilateralBirths inputs ->
  GeneratedOrchestrationMatched name key world error value nameEq tapeL tapeR (generatedGenerationBijection inputs) ->
  L3R37ProposedInput inputs
l3r37ForgetOrderedInput births ordered = MkL3R37ProposedInput births (l3r37ForgetA9 ordered)
