module DGamma.R256InterpretSemanticRoute

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256LegacyObstruction
import DGamma.R256PrependRouteOutput
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret requests on their actual successive returns. A route refusal
||| retains its position; inspect the per-step selector for the reason.
public export
0 r256InterpretSemanticRoute :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (route : R252OrderRoute name before after) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  Either (R252RouteRefusal route) (R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises)
r256InterpretSemanticRoute {final} protocol nameEq keyEq R252OrderDone source blocks premises unique =
  Right (R252ReachedRoute ActorPermutationDone final source blocks premises unique (OperationalActorDone blocks premises))
r256InterpretSemanticRoute {name} {key} {world} {error} {value} protocol nameEq keyEq {before}
    (R252OrderNext middle rest) source blocks premises unique =
  case r256SelectSemanticAdjacent protocol nameEq keyEq before middle source blocks premises unique of
    Left _ => Left R252RefusedHere
    Right (swap ** safety ** step) =>
      case r256InterpretSemanticRoute protocol nameEq keyEq rest (blockSwapTrace step)
          (blockSwapBlocks step) (blockSwapPremises step)
          (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) of
        Left refusal => Left (R252RefusedLater refusal)
        Right suffix => Right (r256PrependRouteOutput swap safety step suffix)
