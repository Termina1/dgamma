module DGamma.CP5L3R6BlockedActivationAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedParentCurrent
import DGamma.CP5L3R6BlockedClosedActivationCurrent
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Normalize the remaining parental comparison to a comparison between
||| actual scanner activations at the closed child stamps, not a match of
||| retained births and not a different endpoint name bijection.
export
0 l3r6BlockedActivationAgreement :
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
  ( (0 paired : generationForward (generatedGenerationBijection inputs)
      (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
        activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))) ->
    renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) = deletedParent (blockedRightClosing cell),
    (0 owners : renameForward (expectedBridgeBijection inputs) (deletedParent (blockedLeftClosing cell)) = deletedParent (blockedRightClosing cell)) ->
    generationForward (generatedGenerationBijection inputs)
      (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
        activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))))
l3r6BlockedActivationAgreement {inputs} leftUnique rightUnique cell =
  case l3r5BlockedParentCurrent cell of
    (leftStamp ** rightStamp ** (leftFound, rightFound, _, toName, toStamp)) =>
      case l3r6BlockedClosedActivationCurrent leftUnique rightUnique cell of
        (leftActivation, rightActivation) =>
          (\paired => toName (trans (cong (generationForward (generatedGenerationBijection inputs))
            (justInjective (trans (sym leftFound) leftActivation)))
            (trans paired (justInjective (trans (sym rightActivation) rightFound)))),
           \owners => trans (cong (generationForward (generatedGenerationBijection inputs))
            (justInjective (trans (sym leftActivation) leftFound)))
            (trans (toStamp owners) (justInjective (trans (sym rightFound) rightActivation))))
