module DGamma.R252PlannedSuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252PlanAndInterpret
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Data.Either
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose two scalar observations, preserving that the route used in
||| the interpreter is exactly the producer's selected route.
public export
0 r252PlannedSuccess :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (route : R252OrderRoute name before after) -> r252PlanOrderRoute nameEq before after = Just route ->
  isRight (r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique) = True ->
  isJust (r252PlanAndInterpret protocol nameEq keyEq before after source blocks premises unique) = True
r252PlannedSuccess {name} {key} {world} {error} {value} protocol nameEq keyEq before after source blocks premises unique route planned success =
  observe (r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique) Refl success
  where
    0 observe : (seen : Either (R252RouteRefusal route) (R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)) ->
      r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique = seen ->
      isRight seen = True -> isJust (r252PlanAndInterpret protocol nameEq keyEq before after source blocks premises unique) = True
    observe (Left _) _ passed = case passed of Refl impossible
    observe (Right _) exact _ = rewrite planned in rewrite exact in Refl
