module DGamma.R257PlanSemanticRoute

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
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the real planner and semantic interpreter, retaining both observations.
public export
0 r257PlanSemanticRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  Maybe (route : R252OrderRoute name before after **
    output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
    (r252PlanOrderRoute nameEq before after = Just route,
     r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique = Right output))
r257PlanSemanticRoute {name} {key} {world} {error} {value} protocol nameEq keyEq before after source blocks premises unique =
  plan (r252PlanOrderRoute nameEq before after) Refl
  where
    0 plan : (seen : Maybe (R252OrderRoute name before after)) ->
      r252PlanOrderRoute nameEq before after = seen ->
      Maybe (route : R252OrderRoute name before after **
        output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
        (r252PlanOrderRoute nameEq before after = Just route,
         r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique = Right output))
    plan Nothing _ = Nothing
    plan (Just route) planned = run (r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique) Refl
      where
        0 run : (seen : Either (R252RouteRefusal route)
            (R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)) ->
          r256InterpretSemanticRoute protocol nameEq keyEq route source blocks premises unique = seen ->
          Maybe (selected : R252OrderRoute name before after **
            output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
            (r252PlanOrderRoute nameEq before after = Just selected,
             r256InterpretSemanticRoute protocol nameEq keyEq selected source blocks premises unique = Right output))
        run (Left _) _ = Nothing
        run (Right output) reached = Just (route ** output ** (planned, reached))
