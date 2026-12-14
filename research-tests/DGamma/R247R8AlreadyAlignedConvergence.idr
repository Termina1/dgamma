module DGamma.R247R8AlreadyAlignedConvergence

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.R247R8ExecutionFromSelection
import DGamma.R247R8AlreadyAlignedBridge
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The direct canonical stage at the R8 seam for equal mapped support
||| words and an owned cut. Both the no-move operational realization and
||| endpoint bridge are constructed; the incoming all-name cut and the
||| actual canonical capitals remain prerequisites. Original endpoints
||| (including withdrawal rebasing) are not compared here.
public export
0 r247R8AlreadyAlignedConvergence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  supportOrder (canonicalSchedule leftCapital) =
    map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  O20AllNameCut name key world error value nameEq (expectedBridgeBijection inputs)
    (canonicalFinal (canonicalSchedule leftCapital)) (canonicalFinal (canonicalSchedule rightCapital)) ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching **
    CanonicalConvergenceResult name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital operational)
r247R8AlreadyAlignedConvergence protocol nameEq keyEq left right inputs leftCapital rightCapital matching agreed leftUnique rightUnique generated cut =
  case r247R8AlreadyAlignedBridge protocol nameEq keyEq left right inputs leftCapital rightCapital matching leftUnique rightUnique generated cut of
    Left distinct => void (distinct agreed)
    Right (operational ** bridge) =>
      (operational ** MkCanonicalConvergenceResult (r247R8ExecutionFromSelection nameEq keyEq operational) bridge)
