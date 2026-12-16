module DGamma.CP5L3R5FixedInputObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R5OriginalControlCase
import DGamma.CP5L3R5OriginalReadback
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect one coordinate of the exact all-name readback. Only an observed
||| parent mismatch gives an obstruction for this fully fixed comparison.
||| No negative branch is asserted inhabited, nor is another map considered.
export
0 l3r5FixedInputObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  L3R5OriginalReadback name key world error value nameEq keyEq inputs leftCapital rightCapital ->
  (actor : name) ->
  Maybe (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
l3r5FixedInputObstruction readback actor =
  case originalControlCases readback actor of
    L3R5ControlRelated _ => Nothing
    L3R5ControlDifferentTags _ _ _ => Nothing
    L3R5ControlParentMismatch _ _ notControl =>
      Just (\related => notControl (controlsModuloVestigial related actor))
