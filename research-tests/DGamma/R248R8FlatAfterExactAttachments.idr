module DGamma.R248R8FlatAfterExactAttachments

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
import DGamma.R246R8BridgeAfterFlat
import DGamma.R247R8ExecutionFromSelection
import DGamma.R247R8BridgeFromOwnedCut
import DGamma.R247R8FlatBridgeFromOwnedCut
import DGamma.R248TransportAllNameCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Feed a produced, independently indexed all-name cut through the exact
||| R247 flat consumer when both attachments are literal equalities. The
||| selection, A9 and other canonical hypotheses remain real inputs.
public export
0 r248R8FlatAfterExactAttachments :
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
  {ownedLeft, ownedRight : SystemState name key value world error} ->
  O20AllNameCut name key world error value nameEq (expectedBridgeBijection inputs) ownedLeft ownedRight ->
  ownedLeft = operationalTargetFinal operational ->
  ownedRight = canonicalFinal (canonicalSchedule rightCapital) ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right inputs leftCapital
    (operationalTargetTrace operational) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) rightCapital
r248R8FlatAfterExactAttachments protocol nameEq keyEq left right inputs leftCapital rightCapital operational leftUnique rightUnique generated cut leftExact rightExact =
  r247R8FlatBridgeFromOwnedCut protocol nameEq keyEq left right inputs leftCapital rightCapital operational leftUnique rightUnique generated
    (r248TransportAllNameCut leftExact rightExact cut)
