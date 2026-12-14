module DGamma.CP5L3R8ResidualReadbackDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8AssessedRowDemand
import DGamma.CP5L3R8AssessBlockedRow
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Assign a residual demand to the actual original readback choice using
||| exactly the established ancestry and catalog checker. No caller decides
||| which branch is taken.
public export
0 L3R8ResidualReadbackDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  Either
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) -> Type
L3R8ResidualReadbackDemand uniqueL uniqueR matched (Left _) = ()
L3R8ResidualReadbackDemand uniqueL uniqueR matched (Right cell) =
  L3R8AssessedRowDemand (l3r8AssessBlockedRow uniqueL uniqueR matched cell)
