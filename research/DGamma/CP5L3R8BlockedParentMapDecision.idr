module DGamma.CP5L3R8BlockedParentMapDecision

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6BlockedActivationAgreement
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Decide only the immediate parent-generation equation, even when both
||| parents were discarded. Equal generations do not make a catalog match.
export
0 l3r8BlockedParentMapDecision :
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
  Dec (generationForward (generatedGenerationBijection inputs)
    (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
    activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))))
l3r8BlockedParentMapDecision {nameEq} {inputs} uniqueL uniqueR cell =
  case decEq @{nameEq} (renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)))
    (deletedParent (blockedRightClosing cell)) of
    Yes paired => Yes (snd (l3r6BlockedActivationAgreement uniqueL uniqueR cell) paired)
    No unpaired => No (\same => unpaired (fst (l3r6BlockedActivationAgreement uniqueL uniqueR cell) same))
