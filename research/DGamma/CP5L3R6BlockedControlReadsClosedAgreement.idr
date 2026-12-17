module DGamma.CP5L3R6BlockedControlReadsClosedAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R5BlockedParentRelation
import DGamma.CP5L3R5BlockedRelationNecessary
import DGamma.CP5L3R5FiberRelationMetadata
import DGamma.CP5L3R6BlockedActivationAgreement
import DGamma.CP5L3R6BlockedCatalogImage
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Any putative ordinary-boundary result must read back the exact accepted
||| closed parent generations and the exact native catalog images. This is
||| necessity at the co-indexed cell, not a proof a mismatch can occur.
export
0 l3r6BlockedControlReadsClosedAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (0 control : EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor) ->
  ( generationForward (generatedGenerationBijection inputs)
      (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
        activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
    registrationCatalog protocol (yieldTag (fst (l3r5BlockedClosingYield cell))) =
      registrationCatalog protocol (yieldTag (snd (l3r5BlockedClosingYield cell))))
l3r6BlockedControlReadsClosedAgreement leftUnique rightUnique cell control =
  case l3r5FiberRelationMetadata (l3r5BlockedRelationNecessary cell control) of
    (components, parents) =>
      (snd (l3r6BlockedActivationAgreement leftUnique rightUnique cell) (snd (l3r5BlockedParentRelation cell) parents),
       snd (l3r6BlockedCatalogImage cell) components)
