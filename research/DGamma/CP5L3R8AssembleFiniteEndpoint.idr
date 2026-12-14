module DGamma.CP5L3R8AssembleFiniteEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8EndpointRoster
import DGamma.CP5L3R8OutsideRosterAbsent
import DGamma.Metatheory
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Reassemble the exact global target after the finite control roster
||| succeeds. Outside the roster the original registries are both absent;
||| ambient and all table lookups come from the original bridge readback.
export
0 l3r8AssembleFiniteEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  (readback : OriginalEndpointReadback name key world error value nameEq keyEq inputs leftCapital rightCapital) ->
  (0 rows : All (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs))
    (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal)) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)
l3r8AssembleFiniteEndpoint {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftFinal} {rightFinal} {inputs} readback rows =
  MkSystemEquivalentByRenamingModuloVestigial (readbackAmbient readback) (readbackTables readback) selectRow
  where
    0 selectRow : (actor : name) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor
    selectRow actor = case isElem @{nameEq} actor (l3r8EndpointRoster (expectedBridgeBijection inputs) leftFinal rightFinal) of
      Yes member => indexAll member rows
      No missing => case l3r8OutsideRosterAbsent nameEq (expectedBridgeBijection inputs) leftFinal rightFinal actor missing of
        (leftGone, rightGone) => MkEndpointFiberRelatedModuloVestigial (Left (replace
          {p = \pair => MaybeFiberRelatedBy (expectedBridgeBijection inputs) (fst pair) (snd pair)}
          (sym (cong2 (,) leftGone rightGone)) RenamedAbsent))
