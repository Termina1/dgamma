module DGamma.CP5L3R6TryFullOriginalO21

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R5ClassifyOriginalEndpoint
import DGamma.CP5L3R5OriginalReadback
import DGamma.CP5L3R6RefineOriginalRank
import DGamma.CP5L3R6TryOriginalFiniteControls
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Partial decision on the UNCHANGED O21 arguments. Actual native yield
||| ranks can reject differing catalog images; equal ranks do not prove
||| equality. Just Yes contains the full original endpoint relation.
export
0 l3r6TryFullOriginalO21 :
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
  (replayedSpine : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace) ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal) ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital) ->
  Maybe (Dec (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs)))
l3r6TryFullOriginalO21 {name} {key} {world} {error} {value} nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
  leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace replayedSpine replay replayedOccurrences bridge =
    attach (l3r5ClassifyOriginalEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
      leftUnique rightUnique leftRightGeneratedMatched scanner replayedLeftTrace replayedSpine replay replayedOccurrences bridge)
  where
    0 attach : L3R5OriginalReadback name key world error value nameEq keyEq sameInputs leftCapital rightCapital ->
      Maybe (Dec (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs)))
    attach readback = l3r6TryOriginalFiniteControls readback (l3r6RefineOriginalRank leftUnique rightUnique readback)
