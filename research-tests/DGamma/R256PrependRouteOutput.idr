module DGamma.R256PrependRouteOutput

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R252RouteOutput
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose a node only with a suffix on that node's exact returned capital.
public export
0 r256PrependRouteOutput :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, middle, after : List name} -> {initial, final : SystemState name key value world error} ->
  {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (swap : AdjacentActorOrderSwap name before middle) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  R252RouteOutput name key world error value protocol nameEq keyEq middle after
    (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step) ->
  R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises
r256PrependRouteOutput {blocks} {premises} swap safety step suffix =
  R252ReachedRoute (ActorPermutationStep swap (routePermutation suffix))
    (routeFinal suffix) (routeTrace suffix) (routeBlocks suffix) (routePremises suffix) (routeUnique suffix)
    (OperationalActorStep swap (routePermutation suffix) blocks premises safety step (routeRealized suffix))
