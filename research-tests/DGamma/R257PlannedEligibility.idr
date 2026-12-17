module DGamma.R257PlannedEligibility

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import DGamma.R256VerifySemanticCertificate
import DGamma.R257CertifyEligibleRoute
import DGamma.R257PlanSemanticRoute
import DGamma.R257PlannedSemanticSuccess
import DGamma.R257RouteEligibility
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native, noncanonical version of the structural sufficiency result.
public export
0 r257PlannedEligibility :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (route : R252OrderRoute name before after) -> r252PlanOrderRoute nameEq before after = Just route ->
  R257RouteEligibility protocol nameEq keyEq route source blocks premises unique ->
  isJust (r257PlanSemanticRoute protocol nameEq keyEq before after source blocks premises unique) = True
r257PlannedEligibility protocol nameEq keyEq before after source blocks premises unique route planned eligible =
  case r257CertifyEligibleRoute protocol nameEq keyEq route source blocks premises unique eligible of
    (output ** checked) => r257PlannedSemanticSuccess protocol nameEq keyEq before after source blocks premises unique
      route planned output (r256VerifySemanticCertificate checked)
