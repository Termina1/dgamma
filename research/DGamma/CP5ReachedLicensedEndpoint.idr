module DGamma.CP5ReachedLicensedEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedSelectedEndpoint
import DGamma.CP5ReachedSelectedSupport
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Normalize the actual checked closing-free seed and prove exact
||| agreement on the very tape returned by the licensed least search.
||| No effect readback or independence proof about the winner is an input.
export
0 reachedNormalizeLicensedSeed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {seed : Transitions initial final} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) ->
  ReachedTapeData ne ke protocol seed ->
  (least : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin source) edge label permits) (allOccurrenceOrders roster) **
    (NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness least))),
     SystemEquivalent name key world error value ne ke final (certifiedFinal (reachedSelectionExecution (selectedWitness least)))))
reachedNormalizeLicensedSeed source physical = case normalizeReachedLicensedSeed source of
  (best ** ids ** (safeL, safeR)) => (best ** (ids, reachedSelectionEquivalent
    (MkReachedSelectionFrame (seedEmptyOrigin source) (reachedValid0 physical) (reachedFresh physical) safeL safeR
      (seedQuiet source) (quietResult (nativeGuardWord (selectedWitness best))) (seedHealthy source)
      (healthyResult (nativeGuardWord (selectedWitness best))) (seedProvisionTotal source)
      (certifiedTotality (reachedSelectionExecution (selectedWitness best)))
      (reachedDiscipline physical) (nativeWordDiscipline (selectedWitness best))) (reachedSilent physical)))
