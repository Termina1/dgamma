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

||| Project the exact BA health information from the two-run R220 checker
||| output across abstract traces, keeping the dependent totality witness.
export
0 r221SecondHealth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (registryWellFormed @{nameEq} @{keyEq} initial = True, bindings (registry initial) = [],
   registryWellFormed @{nameEq} @{keyEq} leftFinal = True, quiet @{nameEq} @{keyEq} leftFinal = True,
   noFailedFibers leftFinal = True,
   registryWellFormed @{nameEq} @{keyEq} rightFinal = True, quiet @{nameEq} @{keyEq} rightFinal = True,
   noFailedFibers rightFinal = True,
   TraceComponentsTotal nameEq keyEq left, TraceComponentsTotal nameEq keyEq right) ->
  (registryWellFormed @{nameEq} @{keyEq} initial = True, bindings (registry initial) = [],
   registryWellFormed @{nameEq} @{keyEq} rightFinal = True, quiet @{nameEq} @{keyEq} rightFinal = True,
   noFailedFibers rightFinal = True, TraceComponentsTotal nameEq keyEq right)
r221SecondHealth nameEq keyEq left right (initialWF, empty, _, _, _, rightWF, rightQuiet, rightSafe, _, rightTotal) =
  (initialWF, empty, rightWF, rightQuiet, rightSafe, rightTotal)

||| Assemble the existing nominal replay record once all reached fields are
||| supplied, without normalizing the long concrete native trace in this fold.
export
0 r221AssembleReplay :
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
  (RegistryProtocolRanked protocol nameEq finalState, RegistryParentRanksIncrease protocol nameEq finalState,
   PrecedenceAcyclic nameEq finalState, SupportWellFounded nameEq finalState, SupportMatchesActive nameEq keyEq finalState) ->
  TraceIndependent name key world error value keyEq trace ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq trace
r221AssembleReplay protocol nameEq keyEq trace (aligned, discipline, provenance)
  (initialWF, empty, finalWF, quietFinal, noFailures, totality) (ranked, parents, acyclic, support, active) independence =
  MkReplayInvariantBundle aligned discipline initialWF empty finalWF quietFinal noFailures totality
    independence provenance ranked parents acyclic support active
