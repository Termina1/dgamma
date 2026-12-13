module DGamma.CP5L3R5BlockedA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingMetadata
import DGamma.CP5L3R5BlockedClosingRetirement
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual close-forced left retirement inhabits A9's occurrence domain.
||| Its actual A9 image is another retirement of the exact paired stamp.
||| Neither A9 equation compares the two parents or the yield tags.
export
0 l3r5BlockedA9 :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq left **
    (generatedCurrent packet = historyLeftStamp (blockedBirthPair cell),
     generatedRemoval packet = False,
     generatedCurrent (generatedForward matched packet) = historyRightStamp (blockedBirthPair cell),
     generatedRemoval (generatedForward matched packet) = False))
l3r5BlockedA9 {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {inputs} {leftCapital}
  {actor} unique matched cell =
    case generatedEndpointRetirementPacket name key world error value nameEq keyEq left
      (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
      (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) unique
      actor (deletedParent (blockedLeftClosing cell)) (blockedLeftFiber cell) (blockedLeftLookup cell)
      (cong fst (fst (l3r5BlockedClosingMetadata cell)))
      (replace {p = \owner => LocatedActionOccurrence (ORetire owner) left}
        (cong generationName (currentBirthStampExact (historyLeftBirth (blockedBirthPair cell))))
        (fst (l3r5BlockedClosingRetirement cell))) of
      (packet ** (actorExact, retirement)) =>
        both packet retirement (generatedPacketMatchesCurrentBirth name key world error value nameEq keyEq left unique
          packet actor actorExact (historyLeftStamp (blockedBirthPair cell)) (historyLeftBirth (blockedBirthPair cell)))
  where
    0 both : (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      (0 retirement : generatedRemoval packet = False) ->
      (0 same : generatedCurrent packet = historyLeftStamp (blockedBirthPair cell)) ->
      (actual : LocatedGeneratedOrchestration name key world error value nameEq left **
        (generatedCurrent actual = historyLeftStamp (blockedBirthPair cell), generatedRemoval actual = False,
         generatedCurrent (generatedForward matched actual) = historyRightStamp (blockedBirthPair cell),
         generatedRemoval (generatedForward matched actual) = False))
    both packet retirement same = (packet ** (same, retirement,
      trans (sym (generatedForwardGeneration matched packet))
        (trans (cong (generationForward (generatedGenerationBijection inputs)) same)
          (historyStampsMatched (blockedBirthPair cell))),
      trans (generatedForwardKind matched packet) retirement))
