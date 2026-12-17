module DGamma.CP5ExactCanonicalExecution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ExactLicensedEndpoint
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactPart1Endpoints
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactProjectSeed
import DGamma.CP5ExactScannedSeed
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73ExactPart1
import DGamma.CP5Theorem73Reached
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The selected execution on exactly the slots of the checked left seed.
||| A nonempty deck fixes the edge, stable priority, labels, catalogue and
||| ID domain of the least-word proof; the empty case needs no dummy action.
public export
data ExactRetainedMinimum :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  SameOrchestrationModuloGenerated ne ke left right -> Transitions initial seedEnd ->
  List (RegistrationEvent name key world error value) -> List (GuardSlot name key world error value) -> Type where
  ExactEmptyMinimum :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
    {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {seed : Transitions initial seedEnd} ->
    {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
    {events : List (RegistrationEvent name key world error value)} -> {slots : List (GuardSlot name key world error value)} ->
    (0 empty : slots = []) -> (0 checked : CanonicalWord ne ke [] seed) ->
    (0 endpoints : ExactBilateralEndpoint inputs initial) ->
    ExactRetainedMinimum {protocol} inputs seed events slots
  ExactNonemptyMinimum :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
    {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {seed : Transitions initial seedEnd} ->
    {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
    {events : List (RegistrationEvent name key world error value)} -> {slots : List (GuardSlot name key world error value)} ->
    (0 first : GuardSlot name key world error value) -> (0 rest : List (GuardSlot name key world error value)) ->
    (0 retained : slots = first :: rest) ->
    (0 table : WordCatalogEntries protocol (map slotAction (first :: rest))) ->
    (0 source : ReachedLicensedSeed ne ke protocol seed (reachedSlotEdge ne (first :: rest))
      (stableSlotPriority (stableSlotKeys ne protocol finalL (rootBirthAnchors 0 left) events (transitionCount left) (first :: rest)))
      (slotLabel first rest) (catalogueAtID protocol first rest table) (numberSlots 0 (length (first :: rest)))) ->
    (0 result : ExactLicensedCanonicalResult inputs source) -> ExactRetainedMinimum {protocol} inputs seed events slots

||| Keep the accepted left scan and its physical projection alongside the
||| minimum on that very deck, without reducing either original at call sites.
public export
record ExactCanonicalExecution
  {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR}
  (inputs : SameOrchestrationModuloGenerated ne ke left right) where
  constructor MkExactCanonicalExecution
  {0 gamma : Type}
  {0 stage : name -> Type}
  {0 effect : (actor : name) -> stage actor -> EffFn gamma}
  {0 model : ExactPhysicalRealization ne ke left stage effect}
  0 exactCanonicalGuardInputs : GuardInputRoster ne ke left right inputs
  0 exactCanonicalScan : ReachedPruneScan ne left (leftFinalIndex (generatedRegistrationTree inputs))
    (leftChronology (retainedBirthChronologies exactCanonicalGuardInputs))
  0 exactCanonicalSeed : ExactScannedSeed {protocol} model (leftFinalIndex (generatedRegistrationTree inputs))
  0 exactCanonicalMinimum : ExactRetainedMinimum {protocol} inputs
    (seedTracePrefix (exactProjectedSeed (generatedSeed exactCanonicalSeed)))
    (leftChronology (retainedBirthChronologies exactCanonicalGuardInputs))
    (seedSlots (exactProjectedSeed (generatedSeed exactCanonicalSeed)))

||| Physical inventory of the original left trace, with its exact kept
||| and omitted occurrences, not merely a set of action labels.
public export
0 exactCanonicalRetainedWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (execution : ExactCanonicalExecution {protocol} inputs) ->
  ReachedRetainedWord ne ke (closingNames (leftFinalIndex (generatedRegistrationTree inputs))) Z left
    (seedSlots (exactProjectedSeed (generatedSeed (exactCanonicalSeed execution))))
exactCanonicalRetainedWord execution = exactSeedRetainedWord (exactProjectedSeed (generatedSeed (exactCanonicalSeed execution)))

public export
0 exactCanonicalTrace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  ExactCanonicalExecution {protocol} inputs -> CertifiedActionTrace name key world error value ne ke initial
exactCanonicalTrace {initial} (MkExactCanonicalExecution _ _ _ (ExactEmptyMinimum _ _ _)) =
  MkCertifiedActionTrace initial NoTransitions TraceComponentsTotalEnd
exactCanonicalTrace (MkExactCanonicalExecution _ _ _ (ExactNonemptyMinimum _ _ _ _ _ normal)) =
  reachedSelectionExecution (selectedWitness (exactLeastWord normal))

export
0 exactCanonicalObservations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (execution : ExactCanonicalExecution {protocol} inputs) -> ExactBilateralEndpoint inputs (certifiedFinal (exactCanonicalTrace execution))
exactCanonicalObservations (MkExactCanonicalExecution _ _ _ (ExactEmptyMinimum _ _ endpoints)) = endpoints
exactCanonicalObservations (MkExactCanonicalExecution _ _ _ (ExactNonemptyMinimum _ _ _ _ _ normal)) = exactLeastEndpoints normal

export
0 exactEmptySeedEndpoints :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {seed : Transitions initial seedEnd} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedConfluenceResult inputs ->
  CanonicalWord ne ke [] seed -> (projection : CanonicalEndpointRelation name key world error value ne ke finalL seedEnd) ->
  endpointWithdrawnNames projection = closingNames (leftFinalIndex (generatedRegistrationTree inputs)) -> ExactBilateralEndpoint inputs initial
exactEmptySeedEndpoints {ne} {ke} {initial} inputs paired WordEnd projection scope =
  exactBilateralThroughSeed inputs paired projection scope (systemEquivalentReflexive ne ke initial)
