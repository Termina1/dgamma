module DGamma.R257CanonicalEligibleSuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import DGamma.R257CertifiedSemanticCanonical
import DGamma.R257PlanSemanticRoute
import DGamma.R257SelectSemanticCanonicalChoice
import DGamma.R257SelectSemanticCanonicalRoute
import DGamma.R256VerifySemanticCertificate
import DGamma.R257CertifyEligibleRoute
import DGamma.R257RouteEligibility
import DGamma.R257SemanticCanonicalChoice
import DGamma.R257SemanticCanonicalSuccess
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual mapped plan plus local eligibility on each native return
||| suffices for the semantic canonical selector. The capitals and input
||| correspondence are still explicit, independent obligations.
public export
0 r257CanonicalEligibleSuccess :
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
  (route : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))) ->
  r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just route ->
  R257RouteEligibility protocol nameEq keyEq route
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
    (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) ->
  isJust (r257SelectSemanticCanonicalRoute protocol nameEq keyEq inputs leftCapital rightCapital matching unique) = True
r257CanonicalEligibleSuccess {name} {key} {world} {error} {value}
    protocol nameEq keyEq inputs leftCapital rightCapital matching unique route planned eligible =
  case r257CertifyEligibleRoute protocol nameEq keyEq route
      (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
      (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) eligible of
    (output ** checked) => r257SemanticCanonicalSuccess protocol nameEq keyEq inputs leftCapital rightCapital matching unique
      route planned output (r256VerifySemanticCertificate checked)
