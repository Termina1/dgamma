module DGamma.R257SealSemanticCanonicalChoice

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
import DGamma.R256CertifiedRequests
import DGamma.R256CertifyInterpretedRoute
import DGamma.R256InterpretSemanticRoute
import DGamma.R257SemanticCanonicalChoice
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| On the actual Right, derive the intermediate request certificate.
public export
0 r257SealSemanticCanonicalChoice :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (route : R252OrderRoute name (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))) ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq
    (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)) ->
  r252PlanOrderRoute nameEq (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital))) = Just route ->
  r256InterpretSemanticRoute protocol nameEq keyEq route
    (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
    (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) = Right output ->
  R257SemanticCanonicalChoice name key world error value protocol nameEq keyEq inputs leftCapital rightCapital unique
r257SealSemanticCanonicalChoice {name} {key} {world} {error} {value}
    protocol nameEq keyEq inputs leftCapital rightCapital unique route output planned reached =
  R257ChoseSemanticCanonical route output planned reached
    (r256CertifiedRequests (r256CertifyInterpretedRoute protocol nameEq keyEq route
      (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
      (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) output reached))
