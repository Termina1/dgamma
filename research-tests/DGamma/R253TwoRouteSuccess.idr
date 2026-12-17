module DGamma.R253TwoRouteSuccess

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

||| Exact result of the interpreter when both real queries return Just.
||| It keeps both operational nodes and the twice-transported uniqueness.
public export
0 r253TwoRouteSuccess :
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
  (secondSwap : AdjacentActorOrderSwap name middle after) ->
  (secondSafe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq secondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)) ->
  (second : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq secondSwap
    (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first) secondSafe) ->
  r248SelectLegacyAdjacent protocol nameEq keyEq middle after (blockSwapTrace first) (blockSwapBlocks first) (blockSwapPremises first)
    (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique) = Just (secondSwap ** secondSafe ** second) ->
  r252InterpretLegacyRoute protocol nameEq keyEq (R252OrderNext middle (R252OrderNext after R252OrderDone)) source blocks premises unique =
    Right (R252ReachedRoute (ActorPermutationStep swap (ActorPermutationStep secondSwap ActorPermutationDone))
      (blockSwapFinal second) (blockSwapTrace second) (blockSwapBlocks second) (blockSwapPremises second)
      (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq second
        (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq first unique))
      (OperationalActorStep swap (ActorPermutationStep secondSwap ActorPermutationDone) blocks premises safe first
        (OperationalActorStep secondSwap ActorPermutationDone (blockSwapBlocks first) (blockSwapPremises first) secondSafe second
          (OperationalActorDone (blockSwapBlocks second) (blockSwapPremises second)))))
r253TwoRouteSuccess protocol nameEq keyEq before middle after source blocks premises unique swap safe first chosen secondSwap secondSafe second returned =
  rewrite chosen in rewrite returned in Refl
