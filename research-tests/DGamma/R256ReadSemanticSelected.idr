module DGamma.R256ReadSemanticSelected

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R256LegacyObstruction
import DGamma.R256ReadAcceptedRoster
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SelectSemanticExact
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a semantic proof only to rule out refusal. The operational output
||| is constructed with the exact family returned by the roster inspector.
public export
0 r256ReadSemanticSelected :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (swap : AdjacentActorOrderSwap name before after) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  r248FindAdjacentOrderSwap nameEq before after = Just swap ->
  r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety ->
  ((actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety **
    r256SelectSemanticAdjacent protocol nameEq keyEq before after source blocks premises unique = Right (swap ** safety ** step))
r256ReadSemanticSelected protocol nameEq keyEq before after source blocks premises unique swap safety nominated safe legacy =
  case r256ReadAcceptedRoster blocks legacy of
    (observed ** exactRoster) =>
      (o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique observed **
       r256SelectSemanticExact protocol nameEq keyEq before after source blocks premises unique swap safety observed nominated safe exactRoster)
