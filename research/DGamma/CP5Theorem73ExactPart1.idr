module DGamma.CP5Theorem73ExactPart1

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactLicensedEndpoint
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactPart1Endpoints
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73Reached
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual licensed minimum and its observations at both sources.
||| The nominal result retains both scanner-indexed Lemma-57 chains.
public export
record ExactLicensedCanonicalResult
  {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {initial, finalL, finalR, seedEnd : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR} {seed : Transitions initial seedEnd}
  {edge : Nat -> Nat -> Bool} {rank : Nat -> Nat} {label : Nat -> Action name key value world error}
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} {roster : List Nat}
  (inputs : SameOrchestrationModuloGenerated ne ke left right)
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) where
  constructor MkExactLicensedCanonicalResult
  0 exactLeastWord : ReachedLicensedMinimum source
  0 exactLeastIDs : NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness exactLeastWord)))
  0 exactLeastEndpoints : ExactBilateralEndpoint inputs (certifiedFinal (reachedSelectionExecution (selectedWitness exactLeastWord)))

||| B′ Part (1) after closing-episode deletion. The projection premise
||| relates the source to the seed, which need not be the winner. Selection
||| is computed by CP5ExactLicensedSearch; Part (2) transports agreement to
||| the other source under its accepted map without comparing two searches.
export
0 exactCanonicalFromLicensedSeed :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {seed : Transitions initial seedEnd} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedConfluenceResult inputs ->
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) ->
  (projection : CanonicalEndpointRelation name key world error value ne ke finalL seedEnd) ->
  endpointWithdrawnNames projection = closingNames (leftFinalIndex (generatedRegistrationTree inputs)) ->
  UniqueRawNameInsertions name key world error value ne ke seed -> registryWellFormed @{ne} @{ke} initial = True ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke seed sl el) -> RealizeLicensedMinimum source {sr} {er} ml ->
  ExactLicensedCanonicalResult inputs source
exactCanonicalFromLicensedSeed inputs confluence source projection scope unique wf ml realize =
  case exactNormalizeLicensedEndpoint source unique wf ml realize of
    (best ** (ids, selected)) => MkExactLicensedCanonicalResult best ids
      (exactBilateralThroughSeed inputs confluence projection scope selected)
