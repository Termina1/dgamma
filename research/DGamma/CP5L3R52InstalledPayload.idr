module DGamma.CP5L3R52InstalledPayload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow one actual committed choice along an installed episode. The
||| provider and its successful dependent value are tracked independently
||| of any other original tape or endpoint map.
public export
0 l3r52InstalledPayload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {start, last : SystemState name key value world error} ->
  (tape : Transitions start last) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  InstalledTrace name key world error value nameEq keyEq actor tape ->
  registryWellFormed @{nameEq} @{keyEq} start = True ->
  (providers : List name) ->
  (snapshot : CommittedSnapshot name key world error value nameEq actor providers start) ->
  (wanted : key) -> (provider : name) ->
  viewLookup @{keyEq} wanted (dependencies (componentDependencies (fiberComponent (committedFiber snapshot))))
    (committedView snapshot) = Just provider ->
  (provided : value wanted **
    ( ConsumerResolutionConstant name key world error value nameEq keyEq actor wanted provider tape,
      ProviderValueTraceResult name key world error value nameEq keyEq provider wanted provided tape ))
l3r52InstalledPayload {name} {key} {world} {error} {value} nameEq keyEq actor {start} {last} tape aligned
    installed valid providers snapshot wanted provider picked =
  consume (resolvedConstantInstalledTrace nameEq keyEq actor wanted provider providers tape installed snapshot picked)
  where
    0 source : {finish : SystemState name key value world error} -> {suffix : Transitions start finish} ->
      ConsumerResolutionConstant name key world error value nameEq keyEq actor wanted provider suffix ->
      resolvedProviderAt @{nameEq} @{keyEq} actor wanted provider start = True
    source (ResolutionConstantEnd hit) = hit
    source (ResolutionConstantStep _ _ hit _) = hit
    0 consume : ConsumerResolutionConstant name key world error value nameEq keyEq actor wanted provider tape ->
      (provided : value wanted **
        ( ConsumerResolutionConstant name key world error value nameEq keyEq actor wanted provider tape,
          ProviderValueTraceResult name key world error value nameEq keyEq provider wanted provided tape ))
    consume resolution = case resolvedProviderData nameEq keyEq actor wanted provider start valid (source resolution) of
      MkResolvedProviderData cell found stable provided present _ =>
        (provided ** (resolution, providerValueConstantTrace nameEq keyEq actor provider wanted provided
          tape aligned valid resolution (MkStableProviderValue cell found stable present)))
