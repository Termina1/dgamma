module DGamma.CP5L3R5BlockedClosingRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5SupportedBirthCoverageSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Actual retirement occurrences forced by the closes. These are in the
||| original tapes at the classified generation names, not canonical events.
export
0 l3r5BlockedClosingRetirement :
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
  (LocatedActionOccurrence (ORetire (generationName (historyLeftStamp (blockedBirthPair cell)))) left,
   LocatedActionOccurrence (ORetire (generationName (historyRightStamp (blockedBirthPair cell)))) right)
l3r5BlockedClosingRetirement {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {left} {right} {leftCapital} {rightCapital} cell =
  (locatedClosingBirthHasRetirement name key world error value nameEq keyEq protocol left
    (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
    (replayDiscipline (chainReplayCapital (capitalPremises leftCapital)))
    (generationName (historyLeftStamp (blockedBirthPair cell))) (deletedParent (blockedLeftClosing cell))
    (deletedComponent (blockedLeftClosing cell)) (generatedRegistrationActionOccurrence (deletedOccurrence (blockedLeftClosing cell)))
    (deletedParentEpisodeCloses (blockedLeftClosing cell)),
   locatedClosingBirthHasRetirement name key world error value nameEq keyEq protocol right
    (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
    (replayDiscipline (chainReplayCapital (capitalPremises rightCapital)))
    (generationName (historyRightStamp (blockedBirthPair cell))) (deletedParent (blockedRightClosing cell))
    (deletedComponent (blockedRightClosing cell)) (generatedRegistrationActionOccurrence (deletedOccurrence (blockedRightClosing cell)))
    (deletedParentEpisodeCloses (blockedRightClosing cell)))
