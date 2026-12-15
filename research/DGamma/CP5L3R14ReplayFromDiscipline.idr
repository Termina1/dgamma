module DGamma.CP5L3R14ReplayFromDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce real replay capital for the given tape once its checked
||| discipline, endpoint health, active-support readback and independence
||| are supplied. Protocol ranks and both acyclicity laws are derived.
public export
0 l3r14ReplayFromDiscipline : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (tape : Transitions initial finalState) ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq tape) ->
  (discipline : RegistrationDiscipline protocol nameEq tape) ->
  registryWellFormed @{nameEq} @{keyEq} initial = True -> bindings (registry initial) = [] ->
  quiet @{nameEq} @{keyEq} finalState = True -> noFailedFibers finalState = True ->
  TraceComponentsTotal nameEq keyEq tape -> TraceIndependent name key world error value keyEq tape ->
  SupportMatchesActive nameEq keyEq finalState ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tape
l3r14ReplayFromDiscipline protocol nameEq keyEq tape aligned discipline wf empty quietFinal noFailure totality independent support =
  build (registrationDisciplineProvenance protocol nameEq tape discipline)
  where
    0 build : RegistrationProvenance protocol nameEq tape ->
      ReplayInvariantBundle name key world error value protocol nameEq keyEq tape
    build provenance = seal
      (reachedRegistryProtocolRanked protocol nameEq keyEq (MkReachedFromEmpty initial tape aligned empty wf) provenance)
      (reachedRegistryParentRanksIncrease protocol nameEq keyEq (MkReachedFromEmpty initial tape aligned empty wf) provenance)
      where
        0 seal : RegistryProtocolRanked protocol nameEq finalState -> RegistryParentRanksIncrease protocol nameEq finalState ->
          ReplayInvariantBundle name key world error value protocol nameEq keyEq tape
        seal ranked ordered = MkReplayInvariantBundle aligned discipline wf empty
          (alignedTraceWellFormedEnd nameEq keyEq tape aligned wf) quietFinal noFailure totality independent provenance
          ranked ordered (disciplinedEndpointPrecedenceAcyclic protocol nameEq keyEq finalState
            (MkReachedFromEmpty initial tape aligned empty wf) discipline)
          (supportCombinedWellFounded protocol nameEq finalState ranked ordered) support
