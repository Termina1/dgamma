module DGamma.CP5L3R4OneStepEndpoint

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
import DGamma.CP5L3R4FirstEndpoint
import DGamma.CP5L3R4OneStepCanonical
import DGamma.CP5L3R4OneStepCanonicalInputs
import DGamma.CP5L3R4IndexedOneStepReduction
import DGamma.CP5L3R4SelectedHistory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| All-name endpoint producer using two genuine Step/Done reductions and
||| their actual sorting/accounting capital. Original scanner, nominal replay
||| and right bridge are still required exactly on the produced schedules.
||| No extra first-shared assertion, canonical substitute endpoint, or
||| unrestricted O21 inhabitation is supplied here.
export
0 l3r4OneStepEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftInputs : OneStepCanonicalInputs name key world error value protocol nameEq keyEq leftTrace) ->
  (rightInputs : OneStepCanonicalInputs name key world error value protocol nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  (0 scanner : AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol leftTrace leftInputs)) (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol rightTrace rightInputs))) ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  (0 replayedSpine : RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol leftTrace leftInputs)))) replayedLeftTrace) ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol leftTrace leftInputs)))) replayedLeftFinal) ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol leftTrace leftInputs))))
      replayedLeftTrace) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol leftTrace leftInputs)) replayedLeftTrace
      replayedOccurrences (DPair.fst (l3r4CanonicalFromOneStep nameEq keyEq protocol rightTrace rightInputs))) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
l3r4OneStepEndpoint nameEq keyEq protocol leftTrace rightTrace sameInputs
  leftInputs rightInputs leftUnique rightUnique generated scanner replayedLeftTrace
  replayedSpine replay replayedOccurrences bridge =
    l3r4EndpointFromFirstCapital nameEq keyEq protocol leftTrace rightTrace sameInputs
      (l3r4CanonicalFromOneStep nameEq keyEq protocol leftTrace leftInputs)
      (l3r4CanonicalFromOneStep nameEq keyEq protocol rightTrace rightInputs)
      leftUnique rightUnique generated scanner replayedLeftTrace replayedSpine replay
      replayedOccurrences bridge
