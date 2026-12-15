module DGamma.R255SelectSemanticAdjacent

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Semantic-legacy selector. A body family for this exact source is an
||| input; the nomination and safety checks are unchanged. This is not the
||| R248 selector and does not run or change its syntax guard.
public export
0 r255SelectSemanticAdjacent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  Maybe (swap : AdjacentActorOrderSwap name before after **
    safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
    OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety)
r255SelectSemanticAdjacent protocol nameEq keyEq before after source blocks premises unique legacy =
  case r248FindAdjacentOrderSwap nameEq before after of
    Nothing => Nothing
    Just swap => case r248CheckSwapSafety nameEq keyEq swap blocks premises of
      Nothing => Nothing
      Just safety => Just (swap ** safety **
        o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique legacy)
