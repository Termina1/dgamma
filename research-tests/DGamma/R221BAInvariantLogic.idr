module DGamma.R221BAInvariantLogic

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Derive all five rank/support endpoint fields from the actual aligned,
||| disciplined, healthy reached run and its produced provenance.
export
0 r221EndpointCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  (AlignedTransitions name key world error value nameEq keyEq trace,
   RegistrationDiscipline protocol nameEq trace,
   RegistrationProvenance protocol nameEq trace) ->
  (registryWellFormed @{nameEq} @{keyEq} initial = True, bindings (registry initial) = [],
   registryWellFormed @{nameEq} @{keyEq} finalState = True, quiet @{nameEq} @{keyEq} finalState = True,
   noFailedFibers finalState = True, TraceComponentsTotal nameEq keyEq trace) ->
  (RegistryProtocolRanked protocol nameEq finalState,
   RegistryParentRanksIncrease protocol nameEq finalState,
   PrecedenceAcyclic nameEq finalState, SupportWellFounded nameEq finalState,
   SupportMatchesActive nameEq keyEq finalState)
r221EndpointCapital {name} {key} {world} {error} {value} protocol nameEq keyEq {initial} {finalState} trace
  (aligned, discipline, provenance) (wellFormed, empty, finalWellFormed, quietFinal, noFailures, totality) =
  (ranked, parents,
   disciplinedEndpointPrecedenceAcyclic protocol nameEq keyEq finalState reached discipline,
   supportCombinedWellFounded protocol nameEq finalState ranked parents,
   deletionPremisesGiveSupportMatchesActive protocol nameEq keyEq initial finalState trace aligned discipline
     wellFormed empty quietFinal noFailures totality)
  where
    0 reached : ReachedFromEmpty name key world error value nameEq keyEq finalState
    reached = MkReachedFromEmpty initial trace aligned empty wellFormed
    0 ranked : RegistryProtocolRanked protocol nameEq finalState
    ranked = reachedRegistryProtocolRanked protocol nameEq keyEq reached provenance
    0 parents : RegistryParentRanksIncrease protocol nameEq finalState
    parents = reachedRegistryParentRanksIncrease protocol nameEq keyEq reached provenance
