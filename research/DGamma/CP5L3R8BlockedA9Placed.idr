module DGamma.CP5L3R8BlockedA9Placed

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
import DGamma.CP5L3R8A9AfterGenerationBirth
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8PlacedRetirementPacket
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow A9 from the exact retirement in the native cursor placement.
||| The image retires the paired right generation AFTER its own birth. No
||| equality with the right discipline's chosen retirement is needed.
export
0 l3r8BlockedA9Placed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (placed : L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq left
    (historyLeftStamp (blockedBirthPair cell)) (blockedLeftClosing cell)) ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq left **
    ( locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal (actualRetirement placed),
      generatedRemoval packet = False, generatedRemoval (generatedForward matched packet) = False,
      generatedCurrent packet = historyLeftStamp (blockedBirthPair cell),
      generatedCurrent (generatedForward matched packet) = historyRightStamp (blockedBirthPair cell),
      LT (generationBirthOrdinal (historyRightStamp (blockedBirthPair cell)))
        (locatedActionOrdinal (generatedOccurrence (generatedForward matched packet)))))
l3r8BlockedA9Placed {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftFinal} {left} {inputs} {leftCapital}
  {actor} unique matched cell placed =
  case l3r8PlacedRetirementPacket nameEq keyEq left
    (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
    (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) unique
    (generationName (historyLeftStamp (blockedBirthPair cell))) (deletedParent (blockedLeftClosing cell))
    (blockedLeftFiber cell)
    (trans (cong (\owner => lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry leftFinal)) actorExact)
      (blockedLeftLookup cell)) (cong fst (fst (l3r5BlockedClosingMetadata cell))) (actualRetirement placed) of
    (packet ** (actorPlaced, kind, site)) => finish packet kind site
      (generatedPacketMatchesCurrentBirth name key world error value nameEq keyEq left unique packet actor
        (trans actorPlaced actorExact) (historyLeftStamp (blockedBirthPair cell)) (historyLeftBirth (blockedBirthPair cell)))
  where
    0 actorExact : generationName (historyLeftStamp (blockedBirthPair cell)) = actor
    actorExact = cong generationName (currentBirthStampExact (historyLeftBirth (blockedBirthPair cell)))

    0 finish : (packet : LocatedGeneratedOrchestration name key world error value nameEq left) ->
      (0 kind : generatedRemoval packet = False) ->
      (0 site : locatedActionOrdinal (generatedOccurrence packet) = locatedActionOrdinal (actualRetirement placed)) ->
      (0 stamp : generatedCurrent packet = historyLeftStamp (blockedBirthPair cell)) ->
      (actual : LocatedGeneratedOrchestration name key world error value nameEq left **
        ( locatedActionOrdinal (generatedOccurrence actual) = locatedActionOrdinal (actualRetirement placed),
          generatedRemoval actual = False, generatedRemoval (generatedForward matched actual) = False,
          generatedCurrent actual = historyLeftStamp (blockedBirthPair cell),
          generatedCurrent (generatedForward matched actual) = historyRightStamp (blockedBirthPair cell),
          LT (generationBirthOrdinal (historyRightStamp (blockedBirthPair cell)))
            (locatedActionOrdinal (generatedOccurrence (generatedForward matched actual)))))
    finish packet kind site stamp = (packet ** (site, kind, trans (generatedForwardKind matched packet) kind,
      stamp, imageExact, replace {p = \earlier => LT earlier (locatedActionOrdinal (generatedOccurrence (generatedForward matched packet)))}
        (cong generationBirthOrdinal imageExact) (l3r8A9AfterGenerationBirth nameEq (generatedForward matched packet))))
      where
        0 imageExact : generatedCurrent (generatedForward matched packet) = historyRightStamp (blockedBirthPair cell)
        imageExact = trans (sym (generatedForwardGeneration matched packet)) (trans
          (cong (generationForward (generatedGenerationBijection inputs)) stamp) (historyStampsMatched (blockedBirthPair cell)))
