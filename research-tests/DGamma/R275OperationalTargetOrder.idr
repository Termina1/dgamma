module DGamma.R275OperationalTargetOrder

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| Use the decomposition's actual right-before-left record in the reached
||| tape. The target order determines the pair, not the width of its gap.
public export
0 r275OperationalTargetOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  BlockBefore name key world error value nameEq keyEq (blockSwapTrace step) (actorRight swap) (actorLeft swap)
    (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)
    (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)
r275OperationalTargetOrder {swap} step rightIn leftIn =
  decomposedBlocksFollowOrder (blockSwapBlocks step) (actorRight swap) (actorLeft swap) rightIn leftIn
    (replace {p = BeforeIn (actorRight swap) (actorLeft swap)} (sym (actorAfterExact swap))
      (o19BeforeInPrepend (actorPrefix swap) (BeforeHere Here)))
