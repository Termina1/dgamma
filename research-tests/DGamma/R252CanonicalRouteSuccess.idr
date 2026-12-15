module DGamma.R252CanonicalRouteSuccess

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
import DGamma.R252SelectLegacyCanonicalRoute
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift scalar success at the exact canonical interpreter inputs. No
||| separate canonical trace is substituted for the interpreter result.
public export
0 r252CanonicalRouteSuccess :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  isJust (r252PlanAndInterpret protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
    (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique)) = True ->
  isJust (r252SelectLegacyCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique) = True
r252CanonicalRouteSuccess {name} {key} {world} {error} {value} protocol nameEq keyEq inputs leftCapital rightCapital matching unique pass =
  observe (r252PlanAndInterpret protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
    (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique)) Refl pass
  where
    0 observe :
      (seen : Maybe (route : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
        (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) **
        (r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
          (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just route,
         R252RouteOutput name key world error value protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
          (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
          (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)))) ->
      r252PlanAndInterpret protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
        (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
        (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
        (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) = seen ->
      isJust seen = True ->
      isJust (r252SelectLegacyCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique) = True
    observe Nothing _ accepted = case accepted of Refl impossible
    observe (Just (_ ** (_, _))) exact _ = rewrite exact in Refl
