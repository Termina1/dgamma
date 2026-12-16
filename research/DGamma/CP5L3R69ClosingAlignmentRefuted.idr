module DGamma.CP5L3R69ClosingAlignmentRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R7OriginalEndpointObligation
import DGamma.CP5L3R15OriginalEndpointRefuted
import Decidable.Equality

%default total
%unbound_implicits off

||| O21's missing argument, even allowing the producer to use the unique
||| raw birth witnesses and the two independent canonical schedules.
public export
0 ClosingAlignmentProducer : Type
ClosingAlignmentProducer =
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
  (0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right
    (generatedGenerationBijection inputs)) ->
  ClosingBirthMetadataAligned nameEq (expectedBridgeBijection inputs) left right
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital)))
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital)))

||| R15 already supplies the exact old telescope, including all of the
||| above arguments as well as the genuine scanner and replay witnesses.
||| A producer would revive the refuted accepted-map endpoint theorem.
public export
0 l3r69ClosingAlignmentRefuted : ClosingAlignmentProducer -> Void
l3r69ClosingAlignmentRefuted produce = l3r15OriginalEndpointRefuted
  (\nameEq, keyEq, protocol, left, right, inputs, capitalL, capitalR, uniqueL, uniqueR,
    matched, scanner, replayed, correspondence, endpoint, occurrences, bridge =>
      replayedCanonicalToOriginalEndpointSpike nameEq keyEq protocol left right inputs
        capitalL capitalR uniqueL uniqueR matched scanner replayed correspondence endpoint occurrences bridge
        (produce nameEq keyEq protocol left right inputs capitalL capitalR uniqueL uniqueR matched))
