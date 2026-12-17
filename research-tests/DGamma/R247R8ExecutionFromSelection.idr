module DGamma.R247R8ExecutionFromSelection

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5O19SurfaceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Direct R8 stage for an actual realized bilateral selection. This
||| discharges the execution wrapper, not the incoming selection or the
||| later bridge to the other canonical schedule.
public export
0 r247R8ExecutionFromSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching) ->
  PermutedCanonicalExecution name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital operational
r247R8ExecutionFromSelection nameEq keyEq operational = MkPermutedCanonicalExecution
  (operationalPermutationEndpoint nameEq keyEq (selectedPermutationRealized operational))
  (operationalPermutationSameExternalInputs nameEq (selectedPermutationRealized operational))
