module DGamma.CP5L3R38ApplyAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R37FixedConfluenceObligation
import DGamma.CP5L3R38PremiseChainAt
import DGamma.CP5L3R38ResultAt
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply only a supplied revised claim, at the exact coordinates it receives.
public export
0 l3r38ApplyAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (0 claim : L3R37FixedConfluenceObligation name key value world error) ->
  (protocol : RegistrationProtocol key value world error) ->
  (0 sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace) ->
  L3R38PremiseChainAt protocol sameInputs (L3R38ResultAt protocol sameInputs)
l3r38ApplyAt {nameEq} {keyEq} {initial} {leftFinal} {rightFinal}
  {leftTrace} {rightTrace} claim protocol sameInputs leftAligned rightAligned
  leftDiscipline rightDiscipline initialWellFormed initialEmpty leftQuiet
  rightQuiet leftSuccess rightSuccess leftTotal rightTotal leftIndependent
  rightIndependent proposed =
    claim nameEq keyEq protocol initial leftFinal rightFinal leftTrace rightTrace
      leftAligned rightAligned leftDiscipline rightDiscipline initialWellFormed
      initialEmpty leftQuiet rightQuiet leftSuccess rightSuccess leftTotal
      rightTotal leftIndependent rightIndependent sameInputs proposed
