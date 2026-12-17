module DGamma.R257LegacySingletonSemanticRight

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248SelectLegacyAdjacent
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R256InterpretSemanticRoute
import DGamma.R256LegacyObstruction
import DGamma.R256PrependRouteOutput
import DGamma.R256ReadSemanticSelected
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SelectionFailure
import DGamma.R256SemanticRouteStepExact
import DGamma.R257ReadLegacyInputs
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a known old success only for its source-side checks. The new
||| inspector chooses its own family, replay packet, and exact final tape.
public export
0 r257LegacySingletonSemanticRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, after : List name) -> {initial, final : SystemState name key value world error} ->
  (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  isJust (r248SelectLegacyAdjacent protocol nameEq keyEq before after source blocks premises unique) = True ->
  (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
    r256InterpretSemanticRoute protocol nameEq keyEq (R252OrderNext after R252OrderDone) source blocks premises unique = Right output)
r257LegacySingletonSemanticRight {name} {key} {world} {error} {value}
    protocol nameEq keyEq before after source blocks premises unique accepted =
  case r257ReadLegacyInputs protocol nameEq keyEq before after source blocks premises unique accepted of
    (swap ** safety ** (nominated, passed, eligible)) =>
      case r256ReadSemanticSelected protocol nameEq keyEq before after source blocks premises unique swap safety nominated passed eligible of
        (step ** exact) => finish swap safety step exact
  where
    0 finish : (swap : AdjacentActorOrderSwap name before after) ->
      (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
      (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
      r256SelectSemanticAdjacent protocol nameEq keyEq before after source blocks premises unique = Right (swap ** safety ** step) ->
      (output : R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises **
        r256InterpretSemanticRoute protocol nameEq keyEq (R252OrderNext after R252OrderDone) source blocks premises unique = Right output)
    finish swap safety step exact =
      (r256PrependRouteOutput swap safety step (done swap safety step) **
       r256SemanticRouteStepExact protocol nameEq keyEq R252OrderDone source blocks premises unique swap safety step
         (done swap safety step) exact Refl)
      where
        0 done : (picked : AdjacentActorOrderSwap name before after) ->
          (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq picked source blocks premises) ->
          (reached : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq picked source blocks premises safe) ->
          R252RouteOutput name key world error value protocol nameEq keyEq after after
            (blockSwapTrace reached) (blockSwapBlocks reached) (blockSwapPremises reached)
        done _ _ reached = R252ReachedRoute ActorPermutationDone (blockSwapFinal reached) (blockSwapTrace reached)
          (blockSwapBlocks reached) (blockSwapPremises reached)
          (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq reached unique)
          (OperationalActorDone (blockSwapBlocks reached) (blockSwapPremises reached))
