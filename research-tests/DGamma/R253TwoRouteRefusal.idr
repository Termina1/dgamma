module DGamma.R253TwoRouteRefusal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248SelectLegacyAdjacent
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back the exact second refusal from the finite interpreter. The
||| refusal index certifies that the first request really succeeded.
public export
0 r253TwoRouteRefusal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, middle, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (swap : AdjacentActorOrderSwap name before middle) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (first : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safe) ->
  r248SelectLegacyAdjacent protocol nameEq keyEq before middle source blocks premises unique = Just (swap ** safe ** first) ->
  r248SelectLegacyAdjacent protocol nameEq keyEq middle after (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
    (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Nothing ->
  r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle (R252OrderNext after R252OrderDone)) source blocks premises unique =
    Left (R252RefusedLater R252RefusedHere)
r253TwoRouteRefusal protocol nameEq keyEq before middle after source blocks premises unique swap safe first chosen rejected =
  rewrite chosen in rewrite rejected in Refl
