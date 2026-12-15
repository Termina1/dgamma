module DGamma.R257PlannedSemanticSuccess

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
import DGamma.R257PlanSemanticRoute
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Replay the supplied exact observations as a non-refusal proof, without
||| comparing the equality witnesses that the planner itself stores.
public export
0 r257PlannedSemanticSuccess :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (route : R252OrderRoute name before after) -> r252PlanOrderRoute nameEq before after = Just route ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises) ->
  r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique = Right output ->
  isJust (r257PlanSemanticRoute protocol nameEq keyEq before after source blocks premises unique) = True
r257PlannedSemanticSuccess protocol nameEq keyEq before after source blocks premises unique route planned output reached =
  rewrite planned in rewrite reached in Refl
