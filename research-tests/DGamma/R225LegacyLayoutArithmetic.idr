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
