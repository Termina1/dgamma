module DGamma.CP5L3R6RefineOriginalRank

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R5OriginalControlCase
import DGamma.CP5L3R5OriginalReadback
import DGamma.CP5L3R6ClosedYieldRankTest
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off


||| Native rank triage on the exact blocked cuts, using only existing
||| protocol fields. Nothing is unresolved, never a proof or a refutation.
export
0 l3r6RefineOriginalRank :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  L3R5OriginalReadback name key world error value nameEq keyEq inputs leftCapital rightCapital ->
  (actor : name) ->
  Maybe (Either (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs))))
l3r6RefineOriginalRank leftUnique rightUnique readback actor =
  case originalControlCases readback actor of
    L3R5ControlRelated related => Just (Left related)
    L3R5ControlParentMismatch _ _ invalid => Just (Right (\equivalent => invalid (controlsModuloVestigial equivalent actor)))
    L3R5ControlDifferentTags cell _ _ =>
      case l3r6ClosedYieldRankTest leftUnique rightUnique cell of
        Right obstruction => Just (Right obstruction)
        Left ranksEqual => Nothing
