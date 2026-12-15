module DGamma.R256SemanticRouteStepExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import DGamma.R256LegacyObstruction
import DGamma.R256PrependRouteOutput
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Fold exact selector and continuation observations without comparing tapes.
public export
0 r256SemanticRouteStepExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, middle, after : List name} -> (rest : R252OrderRoute name middle after) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (swap : AdjacentActorOrderSwap name before middle) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (suffix : R252RouteOutput name key world error value protocol nameEq keyEq middle after
    (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)) ->
  r256SelectSemanticAdjacent protocol nameEq keyEq before middle source blocks premises unique = Right (swap ** safety ** step) ->
  r256InterpretSemanticRoute protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
    (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) = Right suffix ->
  r256InterpretSemanticRoute protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique =
    Right (r256PrependRouteOutput swap safety step suffix)
r256SemanticRouteStepExact protocol nameEq keyEq rest source blocks premises unique swap safety step suffix selected continued =
  rewrite selected in rewrite continued in Refl
