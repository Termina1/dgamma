module DGamma.CP5L3R8UseAssessedRowDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8AssessedRowDemand
import DGamma.CP5L3R8OpenBlockedRow
import DGamma.CP5L3R8OpenOutputIffControl
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a residual demand to produce the local row. Necessity consumes a
||| global result so that a deeper ancestry conflict is never presented as
||| a refutation of an unrelated local row.
export
0 l3r8UseAssessedRowDemand :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  {0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)} ->
  {cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (observed : Either
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (Either
      (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
      (L3R8OpenBlockedRow name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell))) ->
  ( (L3R8AssessedRowDemand observed -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor),
    (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) -> L3R8AssessedRowDemand observed))
l3r8UseAssessedRowDemand uniqueL uniqueR (Left resolved) = (\_ => resolved, \_ => ())
l3r8UseAssessedRowDemand uniqueL uniqueR (Right (Left conflict)) = (\impossibleDemand => void impossibleDemand, conflict)
l3r8UseAssessedRowDemand {actor} uniqueL uniqueR (Right (Right openRow)) =
  ( fst (l3r8OpenOutputIffControl uniqueL uniqueR openRow),
    \target => snd (l3r8OpenOutputIffControl uniqueL uniqueR openRow) (controlsModuloVestigial target actor))
