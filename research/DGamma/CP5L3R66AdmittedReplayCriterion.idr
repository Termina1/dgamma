module DGamma.CP5L3R66AdmittedReplayCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R66CapitalCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The endpoint target at each datum of the exact old O21 telescope is
||| equivalent to R43 at that same input. The implications do not call,
||| inhabit, or derive an arm of the old helper or use replay as an oracle.
public export
0 l3r66AdmittedReplayCriterion :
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
  AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace ->
  RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital ->
  ( SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (currentNameBijection (endpointRenaming sameInputs)) ->
      L3R43PortableStaticDemand sameInputs
  , L3R43PortableStaticDemand sameInputs ->
      SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (currentNameBijection (endpointRenaming sameInputs)) )
l3r66AdmittedReplayCriterion nameEq keyEq protocol leftTrace rightTrace sameInputs leftCapital rightCapital
    _ _ _ _ _ _ _ _ _ =
  l3r66CapitalCriterion protocol sameInputs leftCapital rightCapital
