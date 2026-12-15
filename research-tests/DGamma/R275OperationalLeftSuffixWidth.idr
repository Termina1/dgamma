module DGamma.R275OperationalLeftSuffixWidth

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R275BlockTapeCount
import DGamma.R275OperationalLeftStart

%default total
%unbound_implicits off

||| Account for the other end of the actual swap. A reached suffix longer
||| than the source-right suffix takes width from the reached left block;
||| a shorter suffix instead lets that block extend. Neither is assumed.
public export
0 r275OperationalLeftSuffixWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (step : OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety) ->
  (leftIn : Elem (actorLeft swap) targetOrder) ->
  actorBlockTransitionCount (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn) +
    transitionCount (traceAfterBlock (decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn)) =
  actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) +
    transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
r275OperationalLeftSuffixWidth {swap} {blocks} {safety} step leftIn =
  addLeftInjective transposedLeftStart (actorBlockTransitionCount reachedLeft + reachedTail)
    (actorBlockTransitionCount sourceLeft + sourceTail)
    (trans (plusAssociative transposedLeftStart (actorBlockTransitionCount reachedLeft) reachedTail)
      (trans (cong (\start => (start + actorBlockTransitionCount reachedLeft) + reachedTail)
        (sym (r275OperationalLeftStart step leftIn)))
        (trans (sym (r275BlockTapeCount reachedLeft))
          (trans (o19FiniteTraceCount (nonEmptyToFiniteAdjacentSwapDerivation (nonEmptyBlockDerivation (blockSwapWholeDerivation step))))
            (trans (r275BlockTapeCount sourceRight)
              (trans (cong (+ sourceTail) sourceEnd)
                (sym (plusAssociative transposedLeftStart (actorBlockTransitionCount sourceLeft) sourceTail))))))))
  where
    0 sourceLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    sourceLeft = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 sourceRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    sourceRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 reachedLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) (blockSwapTrace step)
    reachedLeft = decomposedBlock (blockSwapBlocks step) (actorLeft swap) leftIn

    0 sourceTail : Nat
    sourceTail = transitionCount (traceAfterBlock sourceRight)

    0 reachedTail : Nat
    reachedTail = transitionCount (traceAfterBlock reachedLeft)

    0 transposedLeftStart : Nat
    transposedLeftStart = transitionCount (traceBeforeBlock sourceLeft) + actorBlockTransitionCount sourceRight

    0 sourceEnd : transitionCount (traceBeforeBlock sourceRight) + actorBlockTransitionCount sourceRight =
      transposedLeftStart + actorBlockTransitionCount sourceLeft
    sourceEnd = trans (cong (+ actorBlockTransitionCount sourceRight)
      (o19AdjacentBlockStartCount sourceLeft sourceRight (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)))
      (trans (sym (plusAssociative (transitionCount (traceBeforeBlock sourceLeft)) (actorBlockTransitionCount sourceLeft)
        (actorBlockTransitionCount sourceRight)))
        (trans (cong (transitionCount (traceBeforeBlock sourceLeft) +)
          (plusCommutative (actorBlockTransitionCount sourceLeft) (actorBlockTransitionCount sourceRight)))
          (plusAssociative (transitionCount (traceBeforeBlock sourceLeft)) (actorBlockTransitionCount sourceRight)
            (actorBlockTransitionCount sourceLeft))))
