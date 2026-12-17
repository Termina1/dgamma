module DGamma.R256SemanticCertificate

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameCanonicalCapital
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R252OrderRoute
import DGamma.R252RouteOutput
import DGamma.R256LegacyObstruction
import DGamma.R256PrependRouteOutput
import DGamma.R256SelectionFailure
import DGamma.R256SelectSemanticAdjacent
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful selector observations on a native route. The suffix is indexed
||| by the actual previous return, including its transported uniqueness.
public export
data R256SemanticCertificate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {before, after : List name} -> R252OrderRoute name before after ->
  {initial, final : SystemState name key value world error} -> (source : Transitions initial final) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  R252RouteOutput name key world error value protocol nameEq keyEq before after source blocks premises -> Type where
  R256SemanticDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {order : List name} -> {initial, final : SystemState name key value world error} ->
    {source : Transitions initial final} ->
    {blocks : ActorBlockDecomposition name key world error value nameEq keyEq order source} ->
    {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
    {unique : UniqueRawNameInsertions name key world error value nameEq keyEq source} ->
    R256SemanticCertificate protocol nameEq keyEq R252OrderDone source blocks premises unique
      (R252ReachedRoute ActorPermutationDone final source blocks premises unique (OperationalActorDone blocks premises))
  R256SemanticStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {before, middle, after : List name} -> {rest : R252OrderRoute name middle after} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source} ->
    {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
    {unique : UniqueRawNameInsertions name key world error value nameEq keyEq source} ->
    (swap : AdjacentActorOrderSwap name before middle) ->
    (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
    (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
    (0 selected : r256SelectSemanticAdjacent protocol nameEq keyEq before middle source blocks premises unique = Right (swap ** safety ** step)) ->
    {suffix : R252RouteOutput name key world error value protocol nameEq keyEq middle after
      (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)} ->
    (0 verified : R256SemanticCertificate protocol nameEq keyEq rest (blockSwapTrace step) (blockSwapBlocks step) (blockSwapPremises step)
      (blockSwapUniqueInsertions name key world error value protocol nameEq keyEq step unique) suffix) ->
    R256SemanticCertificate protocol nameEq keyEq (R252OrderNext middle rest) source blocks premises unique
      (r256PrependRouteOutput swap safety step suffix)
