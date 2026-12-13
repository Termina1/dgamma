module DGamma.CP5L3R6BlockedParentBirthStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedParentCurrent
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedYieldParentBirths
import DGamma.CP5L3R6PrefixParentCurrentStamp
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On both originals the actual yielding parent's earlier native Insert has
||| the exact stamp stored in that original's accepted current environment.
||| No step equates the two parental stamps across the generation map.
export
0 l3r6BlockedParentBirthStamp :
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
  (leftStamp : RegistrationGeneration name ** rightStamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} (deletedParent (blockedLeftClosing cell))
      (leftFinalGenerations (generatedRegistrationTree inputs)) = Just leftStamp,
     lookupCurrentGeneration @{nameEq} (deletedParent (blockedRightClosing cell))
      (rightFinalGenerations (generatedRegistrationTree inputs)) = Just rightStamp,
     leftStamp = MkRegistrationGeneration (deletedParent (blockedLeftClosing cell))
       (locatedActionOrdinal (fst (l3r6BlockedYieldParentBirths cell))),
     rightStamp = MkRegistrationGeneration (deletedParent (blockedRightClosing cell))
       (locatedActionOrdinal (snd (l3r6BlockedYieldParentBirths cell))),
     LT (generationBirthOrdinal leftStamp) (registrationOrdinal (deletedOccurrence (blockedLeftClosing cell))),
     LT (generationBirthOrdinal rightStamp) (registrationOrdinal (deletedOccurrence (blockedRightClosing cell)))))
l3r6BlockedParentBirthStamp {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {left} {right} {inputs} leftUnique rightUnique cell =
  case l3r5BlockedParentCurrent cell of
    (leftStamp ** rightStamp ** (leftFound, rightFound, _, _, _)) =>
      case l3r6PrefixParentCurrentStamp nameEq keyEq
        (beforeRegistration (deletedOccurrence (blockedLeftClosing cell)))
        (MoreTransitions (registrationTransition (deletedOccurrence (blockedLeftClosing cell)))
          (afterRegistration (deletedOccurrence (blockedLeftClosing cell))))
        (registrationDecomposition (deletedOccurrence (blockedLeftClosing cell))) leftUnique
        (deletedParent (blockedLeftClosing cell))
        (fiberParent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))))
        (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))))
        (fst (l3r6BlockedYieldParentBirths cell)) leftStamp
        (acceptedLeftCurrentBirth name key world error value nameEq left right
          (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
          (deletedParent (blockedLeftClosing cell)) leftStamp leftFound) of
        (leftEarlier, leftOrder) =>
          case l3r6PrefixParentCurrentStamp nameEq keyEq
            (beforeRegistration (deletedOccurrence (blockedRightClosing cell)))
            (MoreTransitions (registrationTransition (deletedOccurrence (blockedRightClosing cell)))
              (afterRegistration (deletedOccurrence (blockedRightClosing cell))))
            (registrationDecomposition (deletedOccurrence (blockedRightClosing cell))) rightUnique
            (deletedParent (blockedRightClosing cell))
            (fiberParent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))))
            (fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))))
            (snd (l3r6BlockedYieldParentBirths cell)) rightStamp
            (acceptedRightCurrentBirth name key world error value nameEq left right
              (generatedGenerationBijection inputs) (generatedRegistrationTree inputs)
              (deletedParent (blockedRightClosing cell)) rightStamp rightFound) of
            (rightEarlier, rightOrder) =>
              (leftStamp ** rightStamp ** (leftFound, rightFound, leftEarlier, rightEarlier, leftOrder, rightOrder))
