module DGamma.R252SelectLegacyCanonicalRoute

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R252OrderRoute
import DGamma.R252PlanAndInterpret
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Restricted canonical selector with a producer-owned order schedule.
||| The right canonical capital fixes the mapped desired word, never an
||| intermediate or returned tape. The left capital supplies the native
||| source, and raw uniqueness is transported through its own reduction.
public export
0 r252SelectLegacyCanonicalRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  Maybe (route : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) **
    (r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just route,
     CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching))
r252SelectLegacyCanonicalRoute {name} {key} {world} {error} {value} protocol nameEq keyEq inputs leftCapital rightCapital matching unique =
  case r252PlanAndInterpret protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
      (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital)
      (canonicalReplayPremises leftCapital)
      (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) of
    Nothing => Nothing
    Just (route ** (planned, output)) => Just (route ** (planned,
      MkCertifiedOperationalCanonicalPermutation (routePermutation output) (routeFinal output)
        (routeTrace output) (routeBlocks output) (routePremises output) (routeRealized output)))
