module DGamma.L2R51PhysicalRanges

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R18ReleaseInterval

%default total
%unbound_implicits off

||| Inclusive Begin/body positions are disjoint, as follows from a
||| literal BlockBefore split. The earlier post-window has at least
||| consumed that block's Begin, even when the intervening gap is empty.
export
0 disjointByPhysicalGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 a, b : name} ->
  {0 initial, final : SystemState name key value world error} -> {0 run : Transitions initial final} ->
  (earlier : LocatedOpenEpisodeBlock name key world error value ne ke a run) ->
  (later : LocatedOpenEpisodeBlock name key world error value ne ke b run) ->
  (0 order : BlockBefore name key world error value ne ke run a b earlier later) ->
  (i, j : Nat) -> LTE (S i) (S (transitionCount (blockBody earlier))) -> LTE (S j) (S (transitionCount (blockBody later))) ->
  Not (transitionCount (traceBeforeBlock earlier) + i = transitionCount (traceBeforeBlock later) + j)
disjointByPhysicalGap {name} {key} {world} {error} {value} {initial} earlier later order i j inEarlier _ same =
  noStrictSelf (replace {p = LTE (S (earlierSize + i))} (sym same) (transitive iToEnd (transitive endToLater (lteAddRight laterSize))))
  where
    0 earlierSize : Nat
    earlierSize = transitionCount (traceBeforeBlock earlier)
    0 laterSize : Nat
    laterSize = transitionCount (traceBeforeBlock later)
    0 width : Nat
    width = S (transitionCount (blockBody earlier))
    0 gap : Nat
    gap = transitionCount (betweenBlocks order)
    0 throughEarlier : Transitions initial (blockEnd earlier)
    throughEarlier = appendTransitions (traceBeforeBlock earlier) (MoreTransitions (beginTransition (blockOpening earlier)) (blockBody earlier))
    0 throughLaterEdge : Transition (blockPreStart later) (blockStart later)
    throughLaterEdge = beginTransition (blockOpening later)
    0 plusOne : {0 x, y, z : SystemState name key value world error} -> (past : Transitions x y) -> (last : Transition y z) ->
      transitionCount (appendTransitions past (MoreTransitions last NoTransitions)) = S (transitionCount past)
    plusOne past last = trans (releaseAppendCount past (MoreTransitions last NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount past) 0)) (cong S (plusZeroRightNeutral (transitionCount past))))
    0 rhsSize : transitionCount (appendTransitions throughEarlier
      (appendTransitions (betweenBlocks order) (MoreTransitions throughLaterEdge NoTransitions))) = S ((earlierSize + width) + gap)
    rhsSize = trans (releaseAppendCount throughEarlier (appendTransitions (betweenBlocks order) (MoreTransitions throughLaterEdge NoTransitions)))
      (trans (cong (transitionCount throughEarlier +) (plusOne (betweenBlocks order) throughLaterEdge))
        (trans (sym (plusSuccRightSucc (transitionCount throughEarlier) gap))
          (cong (\count => S (count + gap))
            (releaseAppendCount (traceBeforeBlock earlier) (MoreTransitions (beginTransition (blockOpening earlier)) (blockBody earlier))))))
    0 openingGap : laterSize = (earlierSize + width) + gap
    openingGap = cong pred (trans (sym (plusOne (traceBeforeBlock later) throughLaterEdge))
      (trans (cong transitionCount (blocksOrderedInGlobal order)) rhsSize))
    0 iToEnd : LTE (S (earlierSize + i)) (earlierSize + width)
    iToEnd = replace {p = \low => LTE low (earlierSize + width)} (sym (plusSuccRightSucc earlierSize i))
      (plusLteMonotoneLeft earlierSize (S i) width inEarlier)
    0 endToLater : LTE (earlierSize + width) laterSize
    endToLater = replace {p = LTE (earlierSize + width)} (sym openingGap) (lteAddRight (earlierSize + width))
    0 noStrictSelf : {0 n : Nat} -> LTE (S n) n -> Void
    noStrictSelf {n = Z} smaller impossible
    noStrictSelf {n = S _} (LTESucc smaller) = noStrictSelf smaller
