module DGamma.R252CanonicalBirthOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246OperationalFinite
import DGamma.R252FiniteBirthOrigin
import Decidable.Equality

%default total
%unbound_implicits off

||| Read a generated birth on this successful canonical route, not on
||| the right canonical capital. The returned stamp follows the actual
||| finite replay bijection; a right-leg bridge is a separate obligation.
public export
0 r252CanonicalBirthOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (original : LocatedGeneratedRegistration child parent component (canonicalTrace (canonicalSchedule leftCapital))) ->
  (reached : LocatedGeneratedRegistration child parent component (operationalTargetTrace operational) **
    (registrationOrdinal (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite
       (selectedPermutationRealized operational))) reached) = registrationOrdinal original,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite
       (selectedPermutationRealized operational)))) (registrationGeneration original) = registrationGeneration reached))
r252CanonicalBirthOrigin operational original = r252FiniteBirthOrigin
  (r246OperationalFinite (selectedPermutationRealized operational)) original
