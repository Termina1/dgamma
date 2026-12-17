module DGamma.R247R8SupportedBirthAfterCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.R246OperationalFinite
import DGamma.R247R8FlatBridgeFromOwnedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume the produced flat bridge at a real supported generated birth.
||| Preserve both canonical witnesses and exhibit both directions of the
||| original generation correspondence, not a physical ordinal equality.
public export
0 r247R8SupportedBirthAfterCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  O20AllNameCut name key world error value nameEq (expectedBridgeBijection inputs)
    (operationalTargetFinal operational) (canonicalFinal (canonicalSchedule rightCapital)) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (reachedBirth : LocatedGeneratedRegistration child parent component (operationalTargetTrace operational)) ->
  isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} child leftFinal = True ->
  (sourceBirth : LocatedGeneratedRegistration child parent component (canonicalTrace (canonicalSchedule leftCapital)) **
    rightBirth : LocatedGeneratedRegistration (renameForward (expectedBridgeBijection inputs) child)
      (renameForward (expectedBridgeBijection inputs) parent) component (canonicalTrace (canonicalSchedule rightCapital)) **
    (sourceBirth = replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence
      (r246OperationalFinite (selectedPermutationRealized operational))) reachedBirth,
     generationForward (generatedGenerationBijection inputs)
       (registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence leftCapital) sourceBirth)) =
       registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence rightCapital) rightBirth),
     generationBackward (generatedGenerationBijection inputs)
       (registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence rightCapital) rightBirth)) =
       registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence leftCapital) sourceBirth)))
r247R8SupportedBirthAfterCut protocol nameEq keyEq left right inputs leftCapital rightCapital operational leftUnique rightUnique generated cut reachedBirth supported =
  case replayedGeneratedBirthMatched (r247R8FlatBridgeFromOwnedCut protocol nameEq keyEq left right inputs leftCapital rightCapital
      operational leftUnique rightUnique generated cut) reachedBirth supported of
    (sourceBirth ** (exact, (rightBirth ** forward))) =>
      (sourceBirth ** rightBirth ** (exact, forward,
        trans (cong (generationBackward (generatedGenerationBijection inputs)) (sym forward))
          (generationLeftInverse (generatedGenerationBijection inputs)
            (registrationGeneration (replayGeneratedRegistrationOrigin (canonicalOccurrenceCorrespondence leftCapital) sourceBirth)))))
