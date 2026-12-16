module DGamma.CP5L3R6BlockedFromClosedCatalogBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R5BlockedInactivity
import DGamma.CP5L3R5BlockedParentRelation
import DGamma.CP5L3R5CleanInactiveRelated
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

||| Positive ordinary branch from evidence about the exact discarded
||| activations and catalog images. Distinct tags are permitted; there is no
||| premise supplying a FiberRelatedBy or changing the accepted name map.
export
0 l3r6BlockedFromClosedCatalogBirths :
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
  (0 paired : generationForward (generatedGenerationBijection inputs)
    (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
      activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))) ->
  (0 images : registrationCatalog protocol (yieldTag (fst (l3r5BlockedClosingYield cell))) =
    registrationCatalog protocol (yieldTag (snd (l3r5BlockedClosingYield cell)))) ->
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor
l3r6BlockedFromClosedCatalogBirths {inputs} leftUnique rightUnique cell paired images =
  case l3r5BlockedInactivity cell of
    (retirement, leftClean, rightClean, _, _) =>
      MkEndpointFiberRelatedModuloVestigial (Left (replace
        {p = \rows => MaybeFiberRelatedBy (expectedBridgeBijection inputs) (fst rows) (snd rows)}
        (sym (cong2 (,) (blockedLeftLookup cell) (blockedRightLookup cell)))
        (RenamedPresent (l3r5CleanInactiveRelated (expectedBridgeBijection inputs)
          (blockedLeftFiber cell) (blockedRightFiber cell) (fst (l3r6BlockedCatalogImage cell) images)
          (fst (l3r5BlockedParentRelation cell) (fst (l3r6BlockedActivationAgreement leftUnique rightUnique cell) paired))
          retirement leftClean rightClean))))
