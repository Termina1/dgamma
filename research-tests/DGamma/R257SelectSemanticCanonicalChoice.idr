module DGamma.R257SelectSemanticCanonicalChoice

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252RouteOutput
import DGamma.R257PlanSemanticRoute
import DGamma.R257SealSemanticCanonicalChoice
import DGamma.R257SemanticCanonicalChoice
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the left capital supplies replay data. The old input correspondence
||| determines the mapped right order without changing any history indices.
public export
0 r257SelectSemanticCanonicalChoice :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  Maybe (R257SemanticCanonicalChoice name key world error value protocol nameEq keyEq inputs leftCapital rightCapital unique)
r257SelectSemanticCanonicalChoice {name} {key} {world} {error} {value}
    protocol nameEq keyEq inputs leftCapital rightCapital unique =
  case r257PlanSemanticRoute protocol nameEq keyEq (supportOrder (canonicalSchedule leftCapital))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
      (canonicalTrace (canonicalSchedule leftCapital)) (canonicalActorBlockDecomposition leftCapital) (canonicalReplayPremises leftCapital)
      (capitalCanonicalUniqueInsertions name key world error value protocol nameEq keyEq leftCapital unique) of
    Nothing => Nothing
    Just (route ** output ** (planned, reached)) =>
      Just (r257SealSemanticCanonicalChoice protocol nameEq keyEq inputs leftCapital rightCapital unique route output planned reached)
