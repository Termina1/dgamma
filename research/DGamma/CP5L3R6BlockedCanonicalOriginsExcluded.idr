module DGamma.CP5L3R6BlockedCanonicalOriginsExcluded

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R6CurrentCanonicalWithdrawal
import DGamma.CP5L3R6WithdrawnCanonicalOriginExcluded
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Neither exact closed child stamp can be read back through the canonical
||| replay's generated-origin map. This is a checked route obstruction on
||| the genuine blocked-cell domain, not a counterexample to O21.
export
0 l3r6BlockedCanonicalOriginsExcluded :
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
  ( (parent : name) -> (component : Component key value world error) ->
    (birth : LocatedGeneratedRegistration (generationName (historyLeftStamp (blockedBirthPair cell))) parent component
      (canonicalTrace (canonicalSchedule leftCapital))) ->
    (0 same : registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence leftCapital) birth) =
      historyLeftStamp (blockedBirthPair cell)) -> Void,
    (parent : name) -> (component : Component key value world error) ->
    (birth : LocatedGeneratedRegistration (generationName (historyRightStamp (blockedBirthPair cell))) parent component
      (canonicalTrace (canonicalSchedule rightCapital))) ->
    (0 same : registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence rightCapital) birth) =
      historyRightStamp (blockedBirthPair cell)) -> Void)
l3r6BlockedCanonicalOriginsExcluded {inputs} {leftCapital} {rightCapital} {actor} leftUnique rightUnique cell =
  (l3r6WithdrawnCanonicalOriginExcluded leftCapital (historyLeftStamp (blockedBirthPair cell))
    (l3r6CurrentCanonicalWithdrawal leftCapital leftUnique actor (blockedLeftWithdrawn cell)
      (historyLeftStamp (blockedBirthPair cell)) (historyLeftBirth (blockedBirthPair cell))),
   l3r6WithdrawnCanonicalOriginExcluded rightCapital (historyRightStamp (blockedBirthPair cell))
    (l3r6CurrentCanonicalWithdrawal rightCapital rightUnique (renameForward (expectedBridgeBijection inputs) actor)
      (blockedRightWithdrawn cell) (historyRightStamp (blockedBirthPair cell)) (historyRightBirth (blockedBirthPair cell))))
