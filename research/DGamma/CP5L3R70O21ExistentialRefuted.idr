module DGamma.CP5L3R70O21ExistentialRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestA9
import DGamma.CP5L3R70ClosingForestCanonical
import DGamma.CP5L3R70ClosingForestInputs
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5L3R70ClosingForestRefuted
import DGamma.CP5L3R70ClosingForestReplay
import DGamma.CP5L3R70ClosingForestUnique
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

||| O21 with a freely chosen Lemma 56 map at the original endpoints.
||| The independent canonical capitals and the exact replay suffix retain
||| all the native hypotheses (including guard-preserving input placement).
||| The original effect and modulo-vestigial control observations are intact.
public export
0 RepairedO21Producer : Type
RepairedO21Producer =
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 controls : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)) ->
  L3R13OriginalReplaySuffix name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital ->
  (raw : NameBijection name ** SystemEquivalentByRenamingModuloVestigial
    name key world error value nameEq keyEq (generatedRegistrationTree inputs) raw)

0 forestAcceptedA9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) forestNames
  (forestTrace False) (forestTrace True) (generatedGenerationBijection forestInputs)
forestAcceptedA9 = replace {p = GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) forestNames
  (forestTrace False) (forestTrace True)} (sym forestHistoryMap) forestA9

||| The counterexample inhabits the entire O21 telescope, even the accepted
||| scanner and exact bridge from an actual replay. It excludes EVERY output
||| bijection, not just the input's fixed map rejected in R69.
export
0 repairedO21Refuted : RepairedO21Producer -> Void
repairedO21Refuted produce = case produce forestNames forestKeys forestProtocol
  (forestTrace False) (forestTrace True) forestInputs (forestCanonical False) (forestCanonical True)
  (forestUnique False) (forestUnique True) forestAcceptedA9
  (forestReplay (forestCanonical False) (forestCanonical True)) of
    (raw ** equivalent) => forestRejectEveryMap (generatedRegistrationTree forestInputs) raw equivalent

0 forestRejectClosingAlignment :
  (left : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace False)) ->
  (right : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace True)) ->
  (replay : L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys
    (forestTrace False) (forestTrace True) forestInputs left right) ->
  ClosingBirthMetadataAligned forestNames (expectedBridgeBijection forestInputs) (forestTrace False) (forestTrace True)
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule left)))
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule right))) -> Void
forestRejectClosingAlignment left right replay aligned = forestRejectEveryMap
  (generatedRegistrationTree forestInputs) (expectedBridgeBijection forestInputs)
  (replayedCanonicalToOriginalEndpointSpike forestNames forestKeys forestProtocol (forestTrace False) (forestTrace True)
    forestInputs left right (forestUnique False) (forestUnique True) forestAcceptedA9
    (scannerCapital replay) (originalReplayedTape replay) (originalReplayRelation replay)
    (originalReplayEndpoint replay) (originalReplayOccurrences replay) (originalReplayBridge replay) aligned)

||| In particular, the proposed missing premise cannot be derived at the
||| accepted map, even with both guard-preserving schedules and their bridge.
export
0 repairedClosingAlignmentRefuted :
  ClosingBirthMetadataAligned forestNames (expectedBridgeBijection forestInputs) (forestTrace False) (forestTrace True)
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule (forestCanonical False))))
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule (forestCanonical True)))) -> Void
repairedClosingAlignmentRefuted = forestRejectClosingAlignment (forestCanonical False) (forestCanonical True)
  (forestReplay (forestCanonical False) (forestCanonical True))
