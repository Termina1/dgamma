module DGamma.CP5ExactLicensedEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactRetainedAccumulator
import DGamma.CP5ExactSelectedControls
import DGamma.CP5ExactSelectedEffects
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 ReachedLicensedMinimum :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {seed : Transitions initial final} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  ReachedLicensedSeed ne ke protocol seed edge rank label permits roster -> Type
ReachedLicensedMinimum {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {edge} {rank} {label} {permits} {roster} source =
  LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin source) edge label permits) (allOccurrenceOrders roster)

||| Native realization of the actual selected cuts: single-cursor forwards,
||| inverse yields, represented raw probes, and common observation coordinates.
||| There is no comparison of composed tape effects or stored accumulators here.
public export
0 RealizeLicensedMinimum :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {seed : Transitions initial final} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  ExactPhysicalRealization ne ke seed sl el -> Type
RealizeLicensedMinimum {ne} {ke} {initial} {seed} source {sr} {er} ml =
  (least : ReachedLicensedMinimum source) ->
  (ids : NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness least)))) ->
  cursorWordSafe (physicalWordR ids) = True ->
  (mr : ExactPhysicalRealization ne ke (certifiedTrace (reachedSelectionExecution (selectedWitness least))) sr er **
    (ExactSelectedRealization ml mr, ExactPairedUndo identityNameBijection ml mr))

||| Licensed search, then compare the real minimum to its checked seed.
||| Neither verification nor transport admits the Phase-1 replay monoid.
export
0 exactNormalizeLicensedEndpoint :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {seed : Transitions initial final} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) ->
  UniqueRawNameInsertions name key world error value ne ke seed -> registryWellFormed @{ne} @{ke} initial = True ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke seed sl el) -> RealizeLicensedMinimum source {sr} {er} ml ->
  (least : ReachedLicensedMinimum source **
    (NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness least))),
     SystemEquivalent name key world error value ne ke final (certifiedFinal (reachedSelectionExecution (selectedWitness least)))))
exactNormalizeLicensedEndpoint source unique wf ml realize = case normalizeReachedLicensedSeed source of
  (best ** ids ** (safeL, safeR)) => case realize best ids safeR of
    (mr ** (model, inverse)) => (best ** (ids, MkSystemEquivalent
      (exactSelectedEndpointEffects ids unique (seedEmptyOrigin source) safeL safeR (seedQuiet source)
        (quietResult (nativeGuardWord (selectedWitness best))) ml mr model)
      (exactSelectedEndpointControls ids unique (seedEmptyOrigin source) wf safeL safeR (seedQuiet source)
        (quietResult (nativeGuardWord (selectedWitness best))) (seedHealthy source) (healthyResult (nativeGuardWord (selectedWitness best)))
        (seedProvisionTotal source) (certifiedTotality (reachedSelectionExecution (selectedWitness best))) ml mr model inverse)))
