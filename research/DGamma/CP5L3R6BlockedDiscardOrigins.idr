module DGamma.CP5L3R6BlockedDiscardOrigins

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6AcceptedDiscardSides
import DGamma.CP5L3R6ScannerDiscardFromEmpty
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the actual scanner records, including both parental activations,
||| specifically at the classified closed child stamps of the fixed input.
||| This does not invent a retained match between the two discard records.
export
0 l3r6BlockedDiscardOrigins :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (L3R6ScannerDiscardOrigin name key world error value nameEq left Z left (historyLeftStamp (blockedBirthPair cell)),
   L3R6ScannerDiscardOrigin name key world error value nameEq right Z right (historyRightStamp (blockedBirthPair cell)))
l3r6BlockedDiscardOrigins {nameEq} {left} {right} {inputs} cell =
  case l3r6AcceptedDiscardSides (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    (leftScan, rightScan) =>
      (l3r6ScannerDiscardFromEmpty nameEq left leftScan (historyLeftStamp (blockedBirthPair cell))
        (deletedClassificationForcesLeftScannerDiscardSpike nameEq (generatedGenerationBijection inputs)
          (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
          (generationTraceCorrespondence (generatedRegistrationTree inputs)) (historyLeftStamp (blockedBirthPair cell)) (blockedLeftClosing cell)),
       l3r6ScannerDiscardFromEmpty nameEq right rightScan (historyRightStamp (blockedBirthPair cell))
        (deletedClassificationForcesRightScannerDiscardSpike nameEq (generatedGenerationBijection inputs)
          (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
          (generationTraceCorrespondence (generatedRegistrationTree inputs)) (historyRightStamp (blockedBirthPair cell)) (blockedRightClosing cell)))
