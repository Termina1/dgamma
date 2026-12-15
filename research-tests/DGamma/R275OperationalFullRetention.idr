module DGamma.R275OperationalFullRetention

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R274OperationalRightStart
import DGamma.R274WholeRightCoordinate
import DGamma.R275BlockHitAt
import DGamma.R275BlockImageRetention
import DGamma.R275FullImageWidth
import DGamma.R275FullWidthCriterion
import DGamma.R275OperationalLeftStart
import DGamma.R275OperationalLeftSuffixWidth
import DGamma.R275OperationalRightGapWidth
import DGamma.R275OperationalTargetOrder
import DGamma.R275WholeLeftCoordinate

%default total
%unbound_implicits off

||| On a supplied genuine Whole with its authoritative reached blocks,
||| full physical retention in both selected blocks is equivalent to an
||| empty native gap and a reached exterior suffix no longer than the
||| original exterior suffix. This does not produce that Whole or license
||| its constituent replays, and a shorter suffix can extend the block.
public export
0 r275OperationalFullRetention : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (rightIn : Elem (actorRight swap) targetOrder) -> (leftIn : Elem (actorLeft swap) targetOrder) ->
  (((R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))
       (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
       (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn),
     R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))
       (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
       (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) ->
    (transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)) = Z,
     LTE (transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)))
         (transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))),
   ((transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn)) = Z,
     LTE (transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)))
         (transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))) ->
    (R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))
       (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))
       (decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn),
     R275BlockImageRetention (wholeBlockFiniteDerivation (blockSwapWholeDerivation step))
       (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
       (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn))))
r275OperationalFullRetention {swap} {blocks} {safety} step rightIn leftIn =
  case r275FullWidthCriterion (actorBlockTransitionCount sourceRight) (actorBlockTransitionCount reachedRight) gapWidth
      (actorBlockTransitionCount sourceLeft) (actorBlockTransitionCount reachedLeft)
      (transitionCount (traceAfterBlock sourceRight)) (transitionCount (traceAfterBlock reachedLeft))
      (r275OperationalRightGapWidth step rightIn leftIn) (r275OperationalLeftSuffixWidth step leftIn) of
    (necessary, sufficient) =>
      (\(retainRight, retainLeft) => necessary
        (r275FullImageWidth chain sourceRight reachedRight retainRight, r275FullImageWidth chain sourceLeft reachedLeft retainLeft),
       \geometry => case sufficient geometry of (rightFits, leftFits) => (right rightFits, left leftFits))
  where
    0 chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (blockSwapTrace step)
    chain = wholeBlockFiniteDerivation (blockSwapWholeDerivation step)

    0 sourceLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    sourceLeft = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 sourceRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    sourceRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 reachedRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) (blockSwapTrace step)
    reachedRight = decomposedBlock (blockSwapBlocks step) (actorRight swap) rightIn

    0 reachedLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)
    reachedLeft = decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn

    0 gapWidth : Nat
    gapWidth = transitionCount (betweenBlocks (r275OperationalTargetOrder step rightIn leftIn))

    0 right : LTE (actorBlockTransitionCount sourceRight) (actorBlockTransitionCount reachedRight) ->
      R275BlockImageRetention chain sourceRight reachedRight
    right fits hit slot bound origin = close (transitive bound fits)
      (trans (cong (+ slot) (r274OperationalRightStart step rightIn))
        (sym (r274WholeRightCoordinate (blockSwapWholeDerivation step) hit slot bound origin)))
      where
        0 close : LT slot (actorBlockTransitionCount reachedRight) ->
          transitionCount (traceBeforeBlock reachedRight) + slot = locatedActionOrdinal hit ->
          (transitionCount (traceBeforeBlock reachedRight) + slot = locatedActionOrdinal hit,
           LT slot (actorBlockTransitionCount reachedRight), OccursIn (locatedTransition hit) (actorBlockTrace reachedRight))
        close inside at = (at, inside, r275BlockHitAt reachedRight hit slot inside at)

    0 left : LTE (actorBlockTransitionCount sourceLeft) (actorBlockTransitionCount reachedLeft) ->
      R275BlockImageRetention chain sourceLeft reachedLeft
    left fits hit slot bound origin = close (transitive bound fits)
      (trans (cong (+ slot) (r275OperationalLeftStart step leftIn))
        (sym (r275WholeLeftCoordinate (blockSwapWholeDerivation step) hit slot bound origin)))
      where
        0 close : LT slot (actorBlockTransitionCount reachedLeft) ->
          transitionCount (traceBeforeBlock reachedLeft) + slot = locatedActionOrdinal hit ->
          (transitionCount (traceBeforeBlock reachedLeft) + slot = locatedActionOrdinal hit,
           LT slot (actorBlockTransitionCount reachedLeft), OccursIn (locatedTransition hit) (actorBlockTrace reachedLeft))
        close inside at = (at, inside, r275BlockHitAt reachedLeft hit slot inside at)
