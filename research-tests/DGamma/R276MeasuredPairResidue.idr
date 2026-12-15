module DGamma.R276MeasuredPairResidue

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19UntouchedCoreSpike
import DGamma.R275BlockTapeCount
import DGamma.R276TransposedExteriorCut

%default total
%unbound_implicits off

||| The two same-tape measured placements determine an actual BlockBefore
||| (not an asserted empty gap) and conserve the trailing exterior count.
||| No equality to a separately assembled decomposition is claimed.
public export
0 r276MeasuredPairResidue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {sourceOrder, targetOrder : List name} -> {swap : AdjacentActorOrderSwap name sourceOrder targetOrder} ->
  {initial, final, reached : SystemState name key value world error} ->
  {source : Transitions initial final} -> {target : Transitions initial reached} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  {safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises} ->
  (whole : WholeBlockSwapDerivation name key world error value protocol nameEq keyEq swap source blocks premises safety target) ->
  (right : O19MeasuredBlock name key world error value nameEq keyEq (actorRight swap) target
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) (actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))) ->
  (left : O19MeasuredBlock name key world error value nameEq keyEq (actorLeft swap) target
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) (actorBlockTransitionCount (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  (ordered : BlockBefore name key world error value nameEq keyEq target (actorRight swap) (actorLeft swap) (measuredBlock right) (measuredBlock left) **
    (transitionCount (betweenBlocks ordered) = Z,
     transitionCount (traceAfterBlock (measuredBlock left)) = transitionCount (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))))
r276MeasuredPairResidue {swap} {blocks} {safety} {source} {target} whole right left =
  certify (o19BlockBeforeByCount target (measuredBlock right) (measuredBlock left)
    (replace {p = LTE (transitionCount (prefixThroughBlock (measuredBlock right)))} atCut reflexive))
  where
    0 sourceRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source
    sourceRight = decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)

    0 sourceLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source
    sourceLeft = decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)

    0 atCut : transitionCount (prefixThroughBlock (measuredBlock right)) = transitionCount (traceBeforeBlock (measuredBlock left))
    atCut = trans (o19PrefixThroughCount (measuredBlock right))
      (trans (cong2 (+) (measuredStart right) (measuredWidth right)) (sym (measuredStart left)))

    0 endExact : transitionCount (traceBeforeBlock (measuredBlock left)) + actorBlockTransitionCount (measuredBlock left) =
      transitionCount (traceBeforeBlock sourceRight) + actorBlockTransitionCount sourceRight
    endExact = trans (cong2 (+) (measuredStart left) (measuredWidth left))
      (sym (r276TransposedExteriorCut sourceLeft sourceRight (safetyBlocksOrdered safety) (safetyBlocksAdjacent safety)))

    0 tails : transitionCount (traceAfterBlock (measuredBlock left)) = transitionCount (traceAfterBlock sourceRight)
    tails = addLeftInjective (transitionCount (traceBeforeBlock sourceRight) + actorBlockTransitionCount sourceRight)
      (transitionCount (traceAfterBlock (measuredBlock left))) (transitionCount (traceAfterBlock sourceRight))
      (trans (cong (+ transitionCount (traceAfterBlock (measuredBlock left))) (sym endExact))
        (trans (sym (r275BlockTapeCount (measuredBlock left)))
          (trans (o19FiniteTraceCount (wholeBlockFiniteDerivation whole)) (r275BlockTapeCount sourceRight))))

    0 certify : (ordered : BlockBefore name key world error value nameEq keyEq target (actorRight swap) (actorLeft swap) (measuredBlock right) (measuredBlock left)) ->
      (ordered : BlockBefore name key world error value nameEq keyEq target (actorRight swap) (actorLeft swap) (measuredBlock right) (measuredBlock left) **
        (transitionCount (betweenBlocks ordered) = Z,
         transitionCount (traceAfterBlock (measuredBlock left)) = transitionCount (traceAfterBlock sourceRight)))
    certify ordered = (ordered ** (plusLeftCancel (transitionCount (prefixThroughBlock (measuredBlock right)))
      (transitionCount (betweenBlocks ordered)) Z
      (trans (sym (o19OrderedBeforeCount target (measuredBlock right) (measuredBlock left) ordered))
        (trans (sym atCut) (sym (plusZeroRightNeutral (transitionCount (prefixThroughBlock (measuredBlock right))))))), tails))
