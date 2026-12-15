module DGamma.R249BlockBeforeOrdinal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native chronological order of the two openings, derived from the exact
||| BlockBefore decomposition rather than from the names in its list index.
public export
0 r249BlockBeforeOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  {actorLeft, actorRight : name} ->
  (prior : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actorLeft trace) ->
  (later : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actorRight trace) ->
  BlockBefore name key world error value nameEq keyEq trace actorLeft actorRight prior later ->
  LT (transitionCount (traceBeforeBlock prior)) (transitionCount (traceBeforeBlock later))
r249BlockBeforeOrdinal prior later ordered =
  dropStep (replace {p = LTE (S (S (transitionCount (traceBeforeBlock prior))))} (sym measured)
      (positive (transitionCount (traceBeforeBlock prior)) (transitionCount (blockBody prior)) (transitionCount (betweenBlocks ordered))))
  where
    0 positive : (start, body, gap : Nat) -> LTE (S (S start)) ((start + S body) + S gap)
    positive Z Z gap = LTESucc (LTESucc LTEZero)
    positive Z (S body) gap = LTESucc (LTESucc LTEZero)
    positive (S start) body gap = LTESucc (positive start body gap)

    0 dropStep : {m, n : Nat} -> LTE (S m) (S n) -> LTE m n
    dropStep (LTESucc less) = less

    0 measured : S (transitionCount (traceBeforeBlock later)) =
      (transitionCount (traceBeforeBlock prior) + S (transitionCount (blockBody prior))) + S (transitionCount (betweenBlocks ordered))
    measured = trans (sym (transitionPrefixLength (traceBeforeBlock later) (beginTransition (blockOpening later))))
      (trans (cong transitionCount (blocksOrderedInGlobal ordered))
        (trans (o19TransitionCountAppend
          (appendTransitions (traceBeforeBlock prior) (MoreTransitions (beginTransition (blockOpening prior)) (blockBody prior)))
          (appendTransitions (betweenBlocks ordered) (MoreTransitions (beginTransition (blockOpening later)) NoTransitions)))
          (trans (cong (\count => count + transitionCount
            (appendTransitions (betweenBlocks ordered) (MoreTransitions (beginTransition (blockOpening later)) NoTransitions)))
            (o19TransitionCountAppend (traceBeforeBlock prior) (MoreTransitions (beginTransition (blockOpening prior)) (blockBody prior))))
            (cong (\count => (transitionCount (traceBeforeBlock prior) + S (transitionCount (blockBody prior))) + count)
              (transitionPrefixLength (betweenBlocks ordered) (beginTransition (blockOpening later)))))))
