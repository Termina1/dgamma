module DGamma.R257RouteEligibility

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R248CheckSwapSafety
import DGamma.R248FindAdjacentOrderSwap
import DGamma.R252OrderRoute
import DGamma.R256LegacyObstruction
import DGamma.R256SelectSemanticAdjacent
import DGamma.R256SelectionFailure
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Sufficient, local conditions for the *planned* order route. Source
||| eligibility is semantic, not the old syntax. The continuation must
||| prove its own guards on the actual selected successor, with no supplied
||| target tape and no premise about a different operational result.
public export
data R257RouteEligibility :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> (route : R252OrderRoute name before after) ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source -> Type where
  R257EligibleDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {before : List name} -> {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
    {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
    {unique : UniqueRawNameInsertions name key world error value nameEq keyEq source} ->
    R257RouteEligibility protocol nameEq keyEq R252OrderDone source blocks premises unique
  R257EligibleStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {before, middle, after : List name} -> {rest : R252OrderRoute name middle after} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
    {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
    {unique : UniqueRawNameInsertions name key world error value nameEq keyEq source} ->
    (swap : AdjacentActorOrderSwap name before middle) ->
    (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
    (0 nominated : r248FindAdjacentOrderSwap nameEq before middle = Just swap) ->
    (0 passed : r248CheckSwapSafety nameEq keyEq swap blocks premises = Just safety) ->
    (0 family : (actor : name) -> (member : Elem actor before) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
    (0 continue : (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
      r256SelectSemanticAdjacent protocol nameEq keyEq before middle source blocks premises unique = Right (swap ** safety ** step) ->
      R257RouteEligibility protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
        (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique)) ->
    R257RouteEligibility protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique
