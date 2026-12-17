module DGamma.CP5ExactCanonicalExecution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactLicensedEndpoint
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactPart1Endpoints
import DGamma.CP5ReachedPruning
import DGamma.CP5Theorem73ExactPart1
import DGamma.CP5Theorem73Reached
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The complete result can also be inhabited by an empty native word,
||| without inventing a name solely to label IDs outside an empty roster.
||| The licensed branch keeps the actual least-word proof, not just its end.
public export
data ExactCanonicalExecution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  SameOrchestrationModuloGenerated ne ke left right -> Type where
  ExactEmptyExecution :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial, finalL, finalR : SystemState name key value world error} ->
    {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
    {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
    (0 endpoints : ExactBilateralEndpoint inputs initial) -> ExactCanonicalExecution {protocol} inputs
  ExactLicensedExecution :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
    {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {seed : Transitions initial seedEnd} ->
    {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
    {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
    {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
    {source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster} ->
    (0 result : ExactLicensedCanonicalResult inputs source) -> ExactCanonicalExecution {protocol} inputs

public export
0 exactCanonicalTrace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  ExactCanonicalExecution {protocol} inputs -> CertifiedActionTrace name key world error value ne ke initial
exactCanonicalTrace {initial} (ExactEmptyExecution _) = MkCertifiedActionTrace initial NoTransitions TraceComponentsTotalEnd
exactCanonicalTrace (ExactLicensedExecution normal) = reachedSelectionExecution (selectedWitness (exactLeastWord normal))

export
0 exactCanonicalObservations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (execution : ExactCanonicalExecution {protocol} inputs) -> ExactBilateralEndpoint inputs (certifiedFinal (exactCanonicalTrace execution))
exactCanonicalObservations (ExactEmptyExecution endpoints) = endpoints
exactCanonicalObservations (ExactLicensedExecution normal) = exactLeastEndpoints normal

export
0 exactCanonicalFromEmptySeed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR, seedEnd : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {seed : Transitions initial seedEnd} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedConfluenceResult inputs ->
  CanonicalWord ne ke [] seed -> (projection : CanonicalEndpointRelation name key world error value ne ke finalL seedEnd) ->
  endpointWithdrawnNames projection = closingNames (leftFinalIndex (generatedRegistrationTree inputs)) -> ExactCanonicalExecution {protocol} inputs
exactCanonicalFromEmptySeed {ne} {ke} {initial} inputs paired WordEnd projection scope =
  ExactEmptyExecution (exactBilateralThroughSeed inputs paired projection scope (systemEquivalentReflexive ne ke initial))
