module DGamma.R275OperationalRightGapWidth

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R274OperationalRightStart
import DGamma.R275OperationalLeftStart
import DGamma.R275OperationalTargetOrder

%default total
%unbound_implicits off

||| The actual reached right block and the actual inter-block gap partition
||| the exact width of the source-right block. Source adjacency alone does
||| not identify the target block's share of that width.
public export
0 r275OperationalRightGapWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn) +
    transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)) =
  actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
r275OperationalRightGapWidth {swap} {blocks} {safety} step rightIn leftIn =
  close (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn)
    (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)
    (r275OperationalTargetOrder step rightIn leftIn)
    (r274OperationalRightStart step rightIn) (r275OperationalLeftStart step leftIn)
  where
    0 sourceStart : Nat
    sourceStart = transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))

    0 sourceWidth : Nat
    sourceWidth = actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))

    0 close : (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (blockSwapTrace step)) ->
      (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)) ->
      (ordered : BlockBefore name key world error value nameEq keyEq (blockSwapTrace step) (actorRight swap) (actorLeft swap) right left) ->
      transitionCount (traceBeforeBlock right) = sourceStart ->
      transitionCount (traceBeforeBlock left) = sourceStart + sourceWidth ->
      actorBlockTransitionCount right + transitionCount (betweenBlocks ordered) = sourceWidth
    close right left ordered rightStart leftStart =
      addLeftInjective sourceStart (actorBlockTransitionCount right + transitionCount (betweenBlocks ordered)) sourceWidth
        (trans (plusAssociative sourceStart (actorBlockTransitionCount right) (transitionCount (betweenBlocks ordered)))
          (trans (cong (\start => (start + actorBlockTransitionCount right) + transitionCount (betweenBlocks ordered)) (sym rightStart))
            (trans (cong (+ transitionCount (betweenBlocks ordered)) (sym (o19PrefixThroughCount right)))
              (trans (sym (o19OrderedBeforeCount (blockSwapTrace step) right left ordered)) leftStart))))
