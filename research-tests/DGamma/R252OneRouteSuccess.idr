module DGamma.R252OneRouteSuccess

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.R248SelectLegacyAdjacent
import DGamma.R252InterpretLegacyRoute
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import Data.Either
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One positive native selector observation is sufficient for a one-step
||| route: the remainder is Done at the exact returned replay state.
public export
0 r252OneRouteSuccess :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = True ->
  isRight (r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext after R252OrderDone) source blocks premises unique) = True
r252OneRouteSuccess {name} {key} {world} {error} {value} protocol nameEq keyEq before after source blocks premises unique positive =
  observe (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) Refl positive
  where
    0 observe : (seen : Maybe (swap : AdjacentActorOrderSwap name before after **
        safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises **
        OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety)) ->
      r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique = seen ->
      isJust seen = True ->
      isRight (r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext after R252OrderDone) source blocks premises unique) = True
    observe Nothing _ accepted = case accepted of Refl impossible
    observe (Just (_ ** _ ** _)) exact _ = rewrite exact in Refl
