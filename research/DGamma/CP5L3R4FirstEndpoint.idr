module DGamma.CP5L3R4FirstEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R1FirstDeletionChildless
import DGamma.CP5L3R2SharedPresentEndpoint
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original O21 endpoints, read the first-selection premise from
||| both certified schedule outputs. These certificates are produced by
||| l3r4OneStepReduction and l3r4FirstCanonicalCapital on the one-step class.
export
0 l3r4EndpointFromFirstCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftProduced : (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace **
    endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)) =
      l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction capital)))) ->
  (rightProduced : (capital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace **
    endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)) =
      l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction capital)))) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  (0 scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs (DPair.fst leftProduced) (DPair.fst rightProduced)) ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  (0 replayedSpine : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule (DPair.fst leftProduced))) replayedLeftTrace) ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule (DPair.fst leftProduced))) replayedLeftFinal) ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule (DPair.fst leftProduced)))
      replayedLeftTrace) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs (DPair.fst leftProduced) replayedLeftTrace
      replayedOccurrences (DPair.fst rightProduced)) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
l3r4EndpointFromFirstCapital {name} {key} {world} {error} {value}
  nameEq keyEq protocol leftTrace rightTrace sameInputs (leftCapital ** leftExact)
  (rightCapital ** rightExact) leftUnique rightUnique generated scanner
  replayedLeftTrace replayedSpine replay replayedOccurrences bridge =
    l3r2FirstSelectedEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs
      leftCapital rightCapital leftUnique rightUnique generated scanner replayedLeftTrace
      replayedSpine replay replayedOccurrences bridge
      (\actor, _, _, _, _, _, _ =>
        ((\birth, member => replace {p = Elem (MkRegistrationGeneration actor birth)} leftExact member),
         (\birth, member => replace
           {p = Elem (MkRegistrationGeneration (renameForward (expectedBridgeBijection sameInputs) actor) birth)}
           rightExact member)))
