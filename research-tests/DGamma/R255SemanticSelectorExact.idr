module DGamma.R255SemanticSelectorExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R255SelectSemanticAdjacent
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Pin the exact semantic-selector return without reducing its replay.
public export
0 r255SemanticSelectorExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (legacy : (actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (swap : AdjacentActorOrderSwap name before after) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  r248FindAdjacentOrderSwap nameEq before after = Just swap ->
  r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety ->
  r255SelectSemanticAdjacent protocol nameEq keyEq before after source blocks premises unique legacy =
    Just (swap ** safety ** o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique legacy)
r255SemanticSelectorExact protocol nameEq keyEq before after source blocks premises unique legacy swap safety nominated safe =
  rewrite nominated in rewrite safe in Refl
