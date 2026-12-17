module DGamma.CP5L3R8FactorOriginalEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4ClassifyOriginalEndpoint
import DGamma.CP5L3R4OriginalEndpointReadback
import DGamma.CP5L3R8ExactRosterDemands
import DGamma.CP5L3R8ExactRosterIffEndpoint
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the exact unrestricted O21 telescope without assuming the
||| finite demands. The forward map is the restricted positive twin;
||| the reverse map reads the demands from a putative original conclusion.
||| No inhabitant of the unconditional O21 obligation is supplied here.
export
0 l3r8FactorOriginalEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  (scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital) ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  (spine : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace) ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal) ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital) ->
  ( (L3R8ExactRosterDemands (l3r4ClassifyOriginalEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
        leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace spine replay replayedOccurrences bridge) ->
      SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (currentNameBijection (endpointRenaming sameInputs))),
    (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (currentNameBijection (endpointRenaming sameInputs)) ->
      L3R8ExactRosterDemands (l3r4ClassifyOriginalEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
        leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace spine replay replayedOccurrences bridge)))
l3r8FactorOriginalEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
  leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace spine replay replayedOccurrences bridge =
  l3r8ExactRosterIffEndpoint leftUnique rightUnique
    (l3r4ClassifyOriginalEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
      leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace spine replay replayedOccurrences bridge)
