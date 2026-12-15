module DGamma.R255WholeFiniteCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| The exported product equation measures the native whole-block path,
||| including when it is projected as an ordinary finite derivation.
public export
0 r255WholeFiniteCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safe target) ->
  finiteAdjacentSwapNodeCount (wholeBlockFiniteDerivation whole) =
    actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safe)) *
    actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safe))
r255WholeFiniteCount {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {source} {target} whole =
  trans (forget (nonEmptyBlockDerivation whole)) (blockCrossingNodeCountExact whole)
  where
    0 forget : (chain : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
      finiteAdjacentSwapNodeCount (nonEmptyToFiniteAdjacentSwapDerivation chain) = nonEmptyAdjacentSwapNodeCount chain
    forget (NonEmptyAdjacentSwap _ _ _ _ _ _ _ _ _ _) = Refl
