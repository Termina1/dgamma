module DGamma.CP5Theorem73ReachedPart1

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.Core
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedPart1Endpoints
import DGamma.CP5ReachedPrintedPremises
import DGamma.CP5ReachedPruning
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedProjectionObserve
import DGamma.CP5ReachedProjectionPair
import DGamma.CP5ReachedProjectionPositions
import DGamma.CP5ReachedProjectionSearch
import DGamma.CP5ReachedProjectionSilence
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedSelectedEndpoint
import DGamma.CP5ReachedSelectedSupport
import DGamma.CP5Theorem73Reached
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the exact IDs produced by the finite checker, without a second
||| search, a supplied winning word, or post-selection assumptions.
export
0 reachedMinimumEquivalent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
  ReachedTapeData ne ke protocol original ->
  {seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial} ->
  {events : List (RegistrationEvent name key world error value)} -> (minimum : ReachedProjectionMinimum seed events) ->
  SystemEquivalent name key world error value ne ke (projectedEnd seed) (certifiedFinal (reachedMinimumExecution minimum))
reachedMinimumEquivalent {ne} {ke} {seed} _ (ReachedEmptyMinimum _) =
  MkSystemEquivalent (effectStateReflexive ke (projectEffectState @{ne} (projectedEnd seed)))
    (MkControlEquivalent (\a => fiberControlMaybeReflexive (lookupFiber @{ne} a (registry (projectedEnd seed)))))
reachedMinimumEquivalent {protocol} {seed} physical (ReachedNonemptyMinimum _ _ _ _ witnessed minimum) =
  reachedSelectionEquivalent {ids = reachedIDs minimum}
    (MkReachedSelectionFrame (seedEmptyOrigin witnessed) (reachedValid0 physical) (reachedProjectionFresh physical seed)
      (reachedSafeSeed minimum) (reachedSafeMinimum minimum) (seedQuiet witnessed)
      (quietResult (nativeGuardWord (selectedWitness (reachedLeast minimum)))) (seedHealthy witnessed)
      (healthyResult (nativeGuardWord (selectedWitness (reachedLeast minimum)))) (seedProvisionTotal witnessed)
      (certifiedTotality (reachedSelectionExecution (selectedWitness (reachedLeast minimum))))
      (wordDiscipline protocol (projectedWord seed) (projectedLicenses seed) (reachedWordNeverRecovers (projectedWord seed) (projectedWordSafe seed)))
      (nativeWordDiscipline (selectedWitness (reachedLeast minimum)))) (reachedProjectionSilence physical seed)

||| The endpoint theorem names the actual selected tape. One record keeps
||| the retained inventory, search witness and the two exact observations
||| together without unfolding either source scan at concrete call sites.
public export
record ReachedPrintedCanonicalResult
  {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkReachedPrintedCanonicalResult
  0 canonicalProjection : ReachedPairProjection protocol inputs
  0 canonicalMinimum : ReachedProjectionMinimum (projectedReference canonicalProjection)
    (rightChronology (retainedBirthChronologies (projectedGuardInputs canonicalProjection)))
  0 canonicalEndpoints : ReachedRightBilateralEndpoint inputs (certifiedFinal (reachedMinimumExecution canonicalMinimum))

||| Native exact-undo A′, with the guard-legal canonical order. This does
||| not assert the refuted unconditional root-first schedule. No native
||| replay independence is derived from the printed Definition 60 laws.
export
0 theorem73CanonicalOrderFreePrinted :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (values : (k : key) -> Equivalence (value k)) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedEpisodeInputs protocol inputs ->
  PrintedTapeIndependent ne ke values left -> PrintedTapeIndependent ne ke values right ->
  ReachedPrintedCanonicalResult {protocol} inputs
theorem73CanonicalOrderFreePrinted {protocol} values inputs physical printedL printedR =
  case theorem73CanonicalSeedOrderFreePrinted values inputs physical printedL printedR of
    (projection ** minimum) => case reachedProjectionEndpointRelation (physicalRight physical)
        (projectedReferenceScan projection) (projectedReference projection) of
      (same ** scope) => MkReachedPrintedCanonicalResult projection minimum
        (reachedBilateralThroughRightSeed inputs (theorem73ConfluenceOrderFreeSilent inputs physical) same scope
          (reachedMinimumEquivalent (physicalRight physical) minimum))
