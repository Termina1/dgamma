module DGamma.R252PlanAndInterpret

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce and interpret one deterministic candidate; keep the exact
||| planner observation on success. Nothing includes both failure to plan
||| and native refusal, not an obstruction to every other possible route.
public export
0 r252PlanAndInterpret :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  Maybe (route : R252OrderRoute name before after **
    (r252PlanOrderRoute nameEq before after = Just route,
     R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises))
r252PlanAndInterpret {name} {key} {world} {error} {value} protocol nameEq keyEq before after source blocks premises unique =
  consume (r252PlanOrderRoute nameEq before after) Refl
  where
    0 consume : (observed : Maybe (R252OrderRoute name before after)) ->
      r252PlanOrderRoute nameEq before after = observed ->
      Maybe (route : R252OrderRoute name before after **
        (r252PlanOrderRoute nameEq before after = Just route,
         R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises))
    consume Nothing _ = Nothing
    consume (Just route) planned = case r252InterpretLegacyRoute protocol nameEq keyEq route source blocks premises unique of
      Left _ => Nothing
      Right output => Just (route ** (planned, output))
