module DGamma.CP5L3R7BlockedParentHistory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedControlReadsClosedAgreement
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ClosedParentYieldMetadata
import DGamma.CP5L3R7CompareGeneratedParents
import DGamma.CP5L3R7ObserveClosedRootParents
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native parental comparison at BOTH real discarded child cuts of the
||| original O21 cell. External root history or either actual retained
||| PARENT birth gives a positive generation/program comparison, or rules out
||| the exact fixed-map row. The only parental unknown is two earlier actual
||| discard arms, returned with their own origin stamps and later Unloads.
||| This does NOT compare the two children's catalog outputs.
export
0 l3r7BlockedParentHistory :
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
    ((event : RegistrationEvent name key world error value **
      birth : ScannedRegistrationBirth name key world error value Z left event **
      (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))) = eventChildGeneration event,
       DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)))),
     (event : RegistrationEvent name key world error value **
      birth : ScannedRegistrationBirth name key world error value Z right event **
      (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))) = eventChildGeneration event,
       DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)))))
    (Either
      (Not (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor))
      ( generationForward (generatedGenerationBijection inputs)
          (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
          activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
        fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) =
          fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))))
l3r7BlockedParentHistory {nameEq} {keyEq} {protocol} {left} {right} {inputs} {leftCapital} {rightCapital}
  uniqueL uniqueR cell =
    case l3r7ObserveClosedRootParents (externalRootGenerationsCoupled inputs) uniqueL uniqueR
      (fst (l3r6BlockedDiscardOrigins cell)) (snd (l3r6BlockedDiscardOrigins cell)) of
      Left (leftAncestor ** rightAncestor ** (leftGenerated, rightGenerated)) =>
        case l3r7CompareGeneratedParents nameEq keyEq left right (generatedGenerationBijection inputs)
          (generatedRegistrationTree inputs) uniqueL uniqueR
          (discardParentBirth (fst (l3r6BlockedDiscardOrigins cell)))
          (discardParentBirth (snd (l3r6BlockedDiscardOrigins cell))) leftGenerated rightGenerated of
          Left olderDiscards => Left olderDiscards
          Right (Left refutes) => Right (Left (\row =>
            refutes (fst (l3r6BlockedControlReadsClosedAgreement uniqueL uniqueR cell row))))
          Right (Right (matched, components)) => Right (Right (matched, trans (sym atLeft) (trans components atRight)))
      Right (Left refutes) => Right (Left (\row =>
        refutes (fst (l3r6BlockedControlReadsClosedAgreement uniqueL uniqueR cell row))))
      Right (Right (matched, shape)) => Right (Right (matched, trans (sym atLeft) (trans (cong snd shape) atRight)))
  where
    0 atLeft : currentBirthComponent (discardParentBirth (fst (l3r6BlockedDiscardOrigins cell))) =
      fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell)))
    atLeft = cong snd (l3r7ClosedParentYieldMetadata nameEq keyEq protocol left (capitalPremises leftCapital) uniqueL
      (fst (l3r6BlockedDiscardOrigins cell)) (blockedLeftClosing cell) (fst (l3r5BlockedClosingYield cell)))

    0 atRight : currentBirthComponent (discardParentBirth (snd (l3r6BlockedDiscardOrigins cell))) =
      fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))
    atRight = cong snd (l3r7ClosedParentYieldMetadata nameEq keyEq protocol right (capitalPremises rightCapital) uniqueR
      (snd (l3r6BlockedDiscardOrigins cell)) (blockedRightClosing cell) (snd (l3r5BlockedClosingYield cell)))
