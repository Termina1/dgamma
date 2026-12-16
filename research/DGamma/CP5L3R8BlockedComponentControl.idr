module DGamma.CP5L3R8BlockedComponentControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedControlReadsClosedAgreement
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6BlockedFromClosedCatalogBirths
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact control equation at a blocked original coordinate: the local row
||| needs the two immediate parent generations and actual yielded output
||| components to agree. No program equality of earlier ancestors suffices.
export
0 l3r8BlockedComponentControl :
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
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  ( ((generationForward (generatedGenerationBijection inputs) (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
        activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
      deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell)) ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor),
    (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor ->
      ( generationForward (generatedGenerationBijection inputs) (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
          activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
        deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell))))
l3r8BlockedComponentControl uniqueL uniqueR cell =
  ( \(paired, same) => l3r6BlockedFromClosedCatalogBirths uniqueL uniqueR cell paired
      (trans (catalogYieldsComponent (fst (l3r5BlockedClosingYield cell)))
        (trans (cong Just same) (sym (catalogYieldsComponent (snd (l3r5BlockedClosingYield cell)))))),
    \row => case l3r6BlockedControlReadsClosedAgreement uniqueL uniqueR cell row of
      (paired, image) => (paired, justInjective (trans (sym (catalogYieldsComponent (fst (l3r5BlockedClosingYield cell))))
        (trans image (catalogYieldsComponent (snd (l3r5BlockedClosingYield cell)))))))
