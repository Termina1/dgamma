module DGamma.R247R8AlreadyAlignedBridge

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.R247SelectAlreadyAlignedOrders
import DGamma.R247R8ExecutionFromSelection
import DGamma.R247R8BridgeFromOwnedCut
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Join the restricted no-move selector and bridge producer. The incoming
||| all-name cut concerns the two authentic canonical endpoints. The exact
||| no-move return identifies its left endpoint with the selected tape's
||| endpoint; no up-to-equivalence change of the tape is used.
public export
0 r247R8AlreadyAlignedBridge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  O20AllNameCut name key world error value nameEq (expectedBridgeBijection inputs)
    (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital)) ->
  Either (Not (supportOrder (canonicalSchedule leftCapital) =
    map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))))
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching **
    ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right inputs leftCapital
      (operationalTargetTrace operational) (permutationOccurrenceCorrespondence (r247R8ExecutionFromSelection nameEq keyEq operational)) rightCapital)
r247R8AlreadyAlignedBridge {name} {key} {world} {error} {value} protocol nameEq keyEq left right inputs leftCapital rightCapital
    matching leftUnique rightUnique generated cut =
  case r247SelectAlreadyAlignedOrders nameEq inputs leftCapital rightCapital matching of
    Left distinct => Left distinct
    Right (operational ** exact) => Right (operational ** r247R8BridgeFromOwnedCut protocol nameEq keyEq left right inputs leftCapital rightCapital
      operational leftUnique rightUnique generated (replace {p = \end => O20AllNameCut name key world error value nameEq
        (expectedBridgeBijection inputs) end (canonicalFinal (canonicalSchedule rightCapital))} (sym (cong DPair.fst exact)) cut))
