module DGamma.R253GapFromContact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R251SerialAppendCount
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Prove zero width of the ordered gap using the two actual block offsets.
||| Only the order field's tape equality is inspected, not the gap's edges.
public export
0 r253GapFromContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b : name} ->
  {initial, final : SystemState name key value world error} ->
  {source : Transitions initial final} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq a source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq b source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source a b left right) ->
  transitionCount (prefixThroughBlock left) = transitionCount (traceBeforeBlock right) ->
  transitionCount (betweenBlocks ordered) = Z
r253GapFromContact left right ordered contact = cancel _ _
  (trans (sym (rightBoundary left right ordered)) (cong S (sym contact)))
  where
    0 cancel : (start, width : Nat) -> start + S width = S start -> width = Z
    cancel Z width exact = cong pred exact
    cancel (S start) width exact = cancel start width (cong pred exact)

    0 rightBoundary :
      (u : LocatedOpenEpisodeBlock name key world error value nameEq keyEq a source) ->
      (v : LocatedOpenEpisodeBlock name key world error value nameEq keyEq b source) ->
      (geometry : BlockBefore name key world error value nameEq keyEq source a b u v) ->
      S (transitionCount (traceBeforeBlock v)) =
        transitionCount (prefixThroughBlock u) + S (transitionCount (betweenBlocks geometry))
    rightBoundary u v geometry =
      trans (sym (transitionPrefixLength (traceBeforeBlock v) (beginTransition (blockOpening v))))
        (trans (cong transitionCount (blocksOrderedInGlobal geometry))
          (trans (r251SerialAppendCount
            (appendTransitions (traceBeforeBlock u) (MoreTransitions (beginTransition (blockOpening u)) (blockBody u)))
            (appendTransitions (betweenBlocks geometry) (MoreTransitions (beginTransition (blockOpening v)) NoTransitions)))
            (cong2 (+)
              (cong transitionCount (sym (appendTransitionsAssociative (traceBeforeBlock u)
                (MoreTransitions (beginTransition (blockOpening u)) NoTransitions) (blockBody u))))
              (transitionPrefixLength (betweenBlocks geometry) (beginTransition (blockOpening v))))))
