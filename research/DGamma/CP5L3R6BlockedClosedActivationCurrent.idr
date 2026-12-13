module DGamma.CP5L3R6BlockedClosedActivationCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedParentCurrent
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerClosedParentCurrentStamp
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The two activation parent generations are literally the actual current
||| parents on their respective originals. This reconciles the historical
||| discard arms with the live registry without matching distinct originals.
export
0 l3r6BlockedClosedActivationCurrent :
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
  ( lookupCurrentGeneration @{nameEq} (deletedParent (blockedLeftClosing cell))
      (leftFinalGenerations (generatedRegistrationTree inputs)) =
        Just (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))),
    lookupCurrentGeneration @{nameEq} (deletedParent (blockedRightClosing cell))
      (rightFinalGenerations (generatedRegistrationTree inputs)) =
        Just (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))))
l3r6BlockedClosedActivationCurrent {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {left} {right} {inputs} leftUnique rightUnique cell =
  case l3r5BlockedParentCurrent cell of
    (leftStamp ** rightStamp ** (leftFound, rightFound, _, _, _)) =>
      (trans leftFound (cong Just (sym (l3r6ScannerClosedParentCurrentStamp nameEq keyEq left
        (historyLeftStamp (blockedBirthPair cell)) leftUnique (fst (l3r6BlockedDiscardOrigins cell)) (blockedLeftClosing cell) leftStamp
        (acceptedLeftCurrentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
          (generatedRegistrationTree inputs) (deletedParent (blockedLeftClosing cell)) leftStamp leftFound)))),
       trans rightFound (cong Just (sym (l3r6ScannerClosedParentCurrentStamp nameEq keyEq right
        (historyRightStamp (blockedBirthPair cell)) rightUnique (snd (l3r6BlockedDiscardOrigins cell)) (blockedRightClosing cell) rightStamp
        (acceptedRightCurrentBirth name key world error value nameEq left right (generatedGenerationBijection inputs)
          (generatedRegistrationTree inputs) (deletedParent (blockedRightClosing cell)) rightStamp rightFound)))))
