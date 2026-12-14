module DGamma.R246R8OccurrenceConsumer

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246CrossTraceOccurrenceAgreement
import DGamma.R246CrossTraceGenerationAgreement
import DGamma.R246CrossTraceReplayAgreement
import DGamma.R246OperationalFinite
import Decidable.Equality

%default total
%unbound_implicits off

||| Consumer compatibility at the exact permuted-execution field used by
||| R8's convergence-to-original-endpoints call. The middle-stage execution
||| is supplied; neither the selector nor either convergence theorem runs.
public export
0 r246R8OccurrenceConsumer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming sameInputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  {operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right sameInputs
    leftCapital rightCapital matching} ->
  (execution : PermutedCanonicalExecution name key world error value protocol nameEq keyEq left right sameInputs leftCapital rightCapital operational) ->
  ({action : Action name key value world error} -> (hit : LocatedActionOccurrence action (operationalTargetTrace operational)) ->
      replayActionOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) hit =
        replayActionOrigin (permutationOccurrenceCorrespondence execution) hit,
   {child, parent : name} -> {component : Component key value world error} ->
     (birth : LocatedGeneratedRegistration child parent component (operationalTargetTrace operational)) ->
       replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) birth =
         replayGeneratedRegistrationOrigin (permutationOccurrenceCorrespondence execution) birth,
   (stamp : RegistrationGeneration name) ->
       generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational)))) stamp =
         generationForward (replayGenerationRenaming (permutationOccurrenceCorrespondence execution)) stamp,
   (stamp : RegistrationGeneration name) ->
       generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational)))) stamp =
         generationBackward (replayGenerationRenaming (permutationOccurrenceCorrespondence execution)) stamp,
   (actor : name) -> (generator : TraceEffectGenerator name key world error value actor (operationalTargetTrace operational)) ->
       replayGeneratorOrigin (finiteDerivationReplayCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) actor generator =
         replayGeneratorOrigin (permutationReplayCorrespondence execution) actor generator,
   (actor : name) -> (stage : IteratorStage name key world error value actor (operationalTargetTrace operational)) ->
       replayIteratorStageOrigin (finiteDerivationReplayCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) actor stage =
         replayIteratorStageOrigin (permutationReplayCorrespondence execution) actor stage)
r246R8OccurrenceConsumer {operational} execution =
  case r246CrossTraceOccurrenceAgreement (selectedPermutationRealized operational) of
    (actions, births) => case r246CrossTraceGenerationAgreement (selectedPermutationRealized operational) of
      (forward, backward) => case r246CrossTraceReplayAgreement (selectedPermutationRealized operational) of
        (generators, stages) => (actions, births, forward, backward, generators, stages)
