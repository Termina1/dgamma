module DGamma.CP5L3R8BlockedEarlierAncestry

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7BlockedActivationDescent
import DGamma.CP5L3R7BlockedParentHistory
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8ScannedClosingClassification
import DGamma.CP5L3R8WalkDiscardAncestry
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine L3R7 A25's two earlier discards into a finite native comparison,
||| with A26's strict descent at the actual blocked cut. The eventual root
||| or retained result is about the final ancestors, not a row at this cut.
export
0 l3r8BlockedEarlierAncestry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  Either
    ( LT (generationBirthOrdinal (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))))
        (generationBirthOrdinal (historyLeftStamp (blockedBirthPair cell))),
      LT (generationBirthOrdinal (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))))
        (generationBirthOrdinal (historyRightStamp (blockedBirthPair cell))),
      L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs)
        (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))))
        (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))))
    (Either
      (Not (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor))
      ( generationForward (generatedGenerationBijection inputs)
          (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
          activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
        fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) =
          fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))))
l3r8BlockedEarlierAncestry {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {left} {right} {inputs} {leftCapital} {rightCapital} uniqueL uniqueR cell =
  case l3r7BlockedParentHistory uniqueL uniqueR cell of
    Right resolved => Right resolved
    Left ((eventL ** birthL ** (stampL, closesL)), (eventR ** birthR ** (stampR, closesR))) =>
      case l3r7BlockedActivationDescent uniqueL uniqueR cell of
        (lowerL, lowerR) => Left (lowerL, lowerR,
          l3r8WalkDiscardAncestry nameEq keyEq protocol left right (generatedGenerationBijection inputs)
            (externalRootGenerationsCoupled inputs) (generatedRegistrationTree inputs)
            (capitalPremises leftCapital) (capitalPremises rightCapital) uniqueL uniqueR
            (replace {p = DeletedGenerationClassification name key world error value nameEq left}
              (sym stampL) (l3r8ScannedClosingClassification nameEq eventL birthL closesL))
            (replace {p = DeletedGenerationClassification name key world error value nameEq right}
              (sym stampR) (l3r8ScannedClosingClassification nameEq eventR birthR closesR)))
