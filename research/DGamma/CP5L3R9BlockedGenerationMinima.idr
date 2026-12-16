module DGamma.CP5L3R9BlockedGenerationMinima

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5L3R9ClosedGenerationMinimum
import DGamma.CP5L3R9GenerationMinimum
import DGamma.CP5L3R9MatchedGenerationMinima
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply minimum production and A9 to the very original generations that
||| C25 has to compare, not to independent placements or guessed stamps.
export
0 l3r9BlockedGenerationMinima :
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
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (firstL : L3R9GenerationMinimum nameEq left (historyLeftStamp (blockedBirthPair cell)) **
    firstR : L3R9GenerationMinimum nameEq right (historyRightStamp (blockedBirthPair cell)) **
    ( generatedRemoval (generatedForward matched (generationMinimumPacket firstL)) = False,
      generatedCurrent (generatedForward matched (generationMinimumPacket firstL)) = historyRightStamp (blockedBirthPair cell),
      locatedActionOrdinal (generatedOccurrence (generatedForward matched (generationMinimumPacket firstL))) =
        locatedActionOrdinal (generatedOccurrence (generationMinimumPacket firstR))))
l3r9BlockedGenerationMinima {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {leftFinal} {rightFinal} {left} {right} {leftCapital} {rightCapital} uniqueL uniqueR matched cell =
  (firstL ** firstR ** l3r9MatchedGenerationMinima nameEq left right matched (historyStampsMatched (blockedBirthPair cell)) firstL firstR)
  where
    0 firstL : L3R9GenerationMinimum nameEq left (historyLeftStamp (blockedBirthPair cell))
    firstL = l3r9ClosedGenerationMinimum nameEq keyEq protocol left (capitalPremises leftCapital) uniqueL (blockedLeftClosing cell)
      (blockedLeftFiber cell)
      (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry leftFinal))
        (cong generationName (currentBirthStampExact (historyLeftBirth (blockedBirthPair cell))))) (blockedLeftLookup cell))
      (cong fst (fst (l3r5BlockedClosingMetadata cell)))

    0 firstR : L3R9GenerationMinimum nameEq right (historyRightStamp (blockedBirthPair cell))
    firstR = l3r9ClosedGenerationMinimum nameEq keyEq protocol right (capitalPremises rightCapital) uniqueR (blockedRightClosing cell)
      (blockedRightFiber cell)
      (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry rightFinal))
        (cong generationName (currentBirthStampExact (historyRightBirth (blockedBirthPair cell))))) (blockedRightLookup cell))
      (cong fst (snd (l3r5BlockedClosingMetadata cell)))
