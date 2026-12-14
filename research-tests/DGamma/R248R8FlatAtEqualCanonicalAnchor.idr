module DGamma.R248R8FlatAtEqualCanonicalAnchor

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
import DGamma.R248ReplaySpanAllNameCut
import DGamma.R248R8FlatFromCanonicalSpan
import Decidable.Equality

%default total
%unbound_implicits off

||| Even a nontrivial realized selection can feed R247 here: if the two
||| actual canonical finals are literally the same state and names are
||| accepted under identity, the right span leg is reflexive. The selected
||| replayed endpoint need not be definitionally that state. No input cut,
||| endpoint relation or operational-target equality is asked for.
public export
0 r248R8FlatAtEqualCanonicalAnchor :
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
  expectedBridgeBijection inputs = identityNameBijection ->
  canonicalFinal (canonicalSchedule leftCapital) = canonicalFinal (canonicalSchedule rightCapital) ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right inputs leftCapital
    (operationalTargetTrace operational) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) rightCapital
r248R8FlatAtEqualCanonicalAnchor {name} {key} {world} {error} {value} protocol nameEq keyEq left right inputs leftCapital rightCapital
    operational leftUnique rightUnique matched identity common =
  r248R8FlatFromCanonicalSpan protocol nameEq keyEq left right inputs leftCapital rightCapital operational leftUnique rightUnique matched identity
    (replace {p = RelationalReplayEndpoint name key world error value nameEq keyEq (canonicalFinal (canonicalSchedule leftCapital))}
      common (relationalReplayEndpointReflexiveSpike nameEq keyEq (canonicalFinal (canonicalSchedule leftCapital))
        (replayFinalWellFormed (canonicalReplayPremises leftCapital))))
