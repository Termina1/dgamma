module DGamma.R253SelectorExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R248CheckLegacyBlocks
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R248SelectLegacyAdjacent
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The three guard equations determine the very replay produced by the selector.
public export
0 r253SelectorExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (swap : AdjacentActorOrderSwap name before after) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (legacy : (actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor
       (blockBody (decomposedBlock blocks actor member))) ->
  r248FindAdjacentOrderSwap nameEq before after = Just swap ->
  r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safe ->
  r248CheckLegacyBlocks blocks = Just legacy ->
  r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique =
    Just (swap ** safe ** o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safe unique legacy)
r253SelectorExact protocol nameEq keyEq before after source blocks premises unique swap safe legacy nomination safety syntax =
  rewrite nomination in rewrite safety in rewrite syntax in Refl
