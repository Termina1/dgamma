module DGamma.R248SelectAndConsumeFlat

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
import DGamma.R248R8FlatAfterExactAttachments
import DGamma.R248SelectLegacyCanonicalAdjacent
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Connect the restricted two-capital selector to R247's flat bridge.
||| Attachments may be proved only for the actual observed success, not
||| for an arbitrary target or a detached permutation. There is no supplied
||| selection or bridge; A9, the two real capitals, and exact attachments
||| are still prerequisites.
public export
0 r248SelectAndConsumeFlat :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  {ownedLeft, ownedRight : SystemState name key value world error} ->
  O20AllNameCut name key world error value nameEq (expectedBridgeBijection inputs) ownedLeft ownedRight ->
  ((operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching) ->
    r248SelectLegacyCanonicalAdjacent protocol nameEq keyEq inputs leftCapital rightCapital matching leftUnique = Just operational ->
    (ownedLeft = operationalTargetFinal operational, ownedRight = canonicalFinal (canonicalSchedule rightCapital))) ->
  Maybe (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching **
    ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right inputs leftCapital
      (operationalTargetTrace operational) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) rightCapital)
r248SelectAndConsumeFlat {name} {key} {world} {error} {value} protocol nameEq keyEq left right inputs leftCapital rightCapital
    leftUnique rightUnique matched cut attach =
  finish (r248SelectLegacyCanonicalAdjacent protocol nameEq keyEq inputs leftCapital rightCapital matching leftUnique) Refl
  where
    0 finish :
      (observed : Maybe (CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching)) ->
      r248SelectLegacyCanonicalAdjacent protocol nameEq keyEq inputs leftCapital rightCapital matching leftUnique = observed ->
      Maybe (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching **
        ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right inputs leftCapital
          (operationalTargetTrace operational) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) rightCapital)
    finish Nothing exact = Nothing
    finish (Just operational) exact = case attach operational exact of
      (leftExact, rightExact) => Just (operational ** r248R8FlatAfterExactAttachments protocol nameEq keyEq left right inputs leftCapital rightCapital
        operational leftUnique rightUnique matched cut leftExact rightExact)
