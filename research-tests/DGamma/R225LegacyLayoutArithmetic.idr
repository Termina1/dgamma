module DGamma.R225LegacyLayoutArithmetic

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R225LegacyColumnBands
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The measured later start leaves no room for an actual native gap.
export
0 legacyGapFromStart :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor trace) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor trace) ->
  (ordered : BlockBefore name key world error value nameEq keyEq trace leftActor rightActor left right) ->
  transitionCount (traceBeforeBlock right) = transitionCount (traceBeforeBlock left) + actorBlockTransitionCount left ->
  transitionCount (betweenBlocks ordered) = 0
legacyGapFromStart {name} {key} {world} {error} {value} left right ordered starts =
  plusLeftCancel (transitionCount (traceBeforeBlock left) + actorBlockTransitionCount left)
    (transitionCount (betweenBlocks ordered)) Z
    (trans (sym (successorEqualityInjective (trans (sym (openingCount (traceBeforeBlock right)
      (beginTransition (blockOpening right))))
      (trans (cong transitionCount (blocksOrderedInGlobal ordered)) nativeCounts))))
      (trans starts (sym (plusZeroRightNeutral (transitionCount (traceBeforeBlock left) + actorBlockTransitionCount left)))))
  where
    0 openingCount : {a, b, c : SystemState name key value world error} ->
      (front : Transitions a b) -> (edge : Transition b c) ->
      transitionCount (appendTransitions front (MoreTransitions edge NoTransitions)) = S (transitionCount front)
    openingCount front edge = trans (o19TransitionCountAppend front (MoreTransitions edge NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount front) Z)) (cong S (plusZeroRightNeutral (transitionCount front))))

    0 nativeCounts :
      transitionCount (appendTransitions (appendTransitions (traceBeforeBlock left) (actorBlockTrace left))
        (appendTransitions (betweenBlocks ordered) (MoreTransitions (beginTransition (blockOpening right)) NoTransitions))) =
      S ((transitionCount (traceBeforeBlock left) + actorBlockTransitionCount left) + transitionCount (betweenBlocks ordered))
    nativeCounts = trans
      (o19TransitionCountAppend (appendTransitions (traceBeforeBlock left) (actorBlockTrace left))
        (appendTransitions (betweenBlocks ordered) (MoreTransitions (beginTransition (blockOpening right)) NoTransitions)))
      (trans (cong2 (+) (o19TransitionCountAppend (traceBeforeBlock left) (actorBlockTrace left))
        (openingCount (betweenBlocks ordered) (beginTransition (blockOpening right))))
        (sym (plusSuccRightSucc (transitionCount (traceBeforeBlock left) + actorBlockTransitionCount left)
          (transitionCount (betweenBlocks ordered)))))

||| Count the whole actual block decomposition, including its own suffix.
export
0 legacyBlockCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  transitionCount trace = (transitionCount (traceBeforeBlock block) + actorBlockTransitionCount block) +
    transitionCount (traceAfterBlock block)
legacyBlockCount block = trans (cong transitionCount (sym (blockDecomposition block)))
  (trans (o19TransitionCountAppend (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))))
    (trans (cong (transitionCount (traceBeforeBlock block) +)
      (cong S (o19TransitionCountAppend (blockBody block) (traceAfterBlock block))))
      (plusAssociative (transitionCount (traceBeforeBlock block)) (actorBlockTransitionCount block)
        (transitionCount (traceAfterBlock block)))))

||| Equal full width and the actual common far cut imply equal suffix
||| widths. No free suffix-length assumption enters the cursor producer.
export
0 legacySuffixCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b : name} ->
  {first, sourceLast, reachedLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {reached : Transitions first reachedLast} ->
  (oldLast : LocatedOpenEpisodeBlock name key world error value nameEq keyEq a source) ->
  (newLast : LocatedOpenEpisodeBlock name key world error value nameEq keyEq b reached) ->
  transitionCount source = transitionCount reached ->
  (transitionCount (traceBeforeBlock oldLast) + actorBlockTransitionCount oldLast) =
    (transitionCount (traceBeforeBlock newLast) + actorBlockTransitionCount newLast) ->
  transitionCount (traceAfterBlock oldLast) = transitionCount (traceAfterBlock newLast)
legacySuffixCount oldLast newLast widthEqual sameEnd =
  plusLeftCancel (transitionCount (traceBeforeBlock oldLast) + actorBlockTransitionCount oldLast)
    (transitionCount (traceAfterBlock oldLast)) (transitionCount (traceAfterBlock newLast))
    (trans (sym (legacyBlockCount oldLast)) (trans widthEqual (trans (legacyBlockCount newLast)
      (cong (+ transitionCount (traceAfterBlock newLast)) (sym sameEnd)))))
