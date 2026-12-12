module DGamma.R233WindowGeometry

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R222MacroAdjacentLayout
import DGamma.R220BATrajectory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual R220 coordinate permutation fixes all ordinals outside
||| the two finite bands. These are numeric facts, not trace comparisons.
export
0 r233OutsidePositionBands :
  ((index : Nat) -> LT index 2 -> renameForward r220PositionSwap index = index,
   (index : Nat) -> LTE 18 index -> renameForward r220PositionSwap index = index)
r233OutsidePositionBands = (before, after)
  where
    0 noPositiveBelowZero : (n : Nat) -> LTE (S n) Z -> Void
    noPositiveBelowZero n LTEZero impossible

    0 before : (index : Nat) -> LT index 2 -> renameForward r220PositionSwap index = index
    before Z bounded = Refl
    before (S Z) bounded = Refl
    before (S (S extra)) (LTESucc (LTESucc bounded)) = absurd (noPositiveBelowZero extra bounded)

    0 difference : (low, high : Nat) -> LTE low high -> (extra : Nat ** high = low + extra)
    difference Z high LTEZero = (high ** Refl)
    difference (S low) (S high) (LTESucc bounded) = case difference low high bounded of
      (extra ** exact) => (extra ** cong S exact)

    0 after : (index : Nat) -> LTE 18 index -> renameForward r220PositionSwap index = index
    after index bounded = case difference 18 index bounded of
      (extra ** exact) => trans (cong (renameForward r220PositionSwap) exact)
        (trans (Builtin.snd (Builtin.snd r220PositionLaw) extra) (sym exact))

||| Assemble a layout before substituting any large fixture state. Inputs
||| are native orders, a physical common prefix, and independent cut reads.
||| The existing right position law is used at the selected right blocks.
export
0 r233LayoutFromCuts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftActor, rightActor : name} ->
  {first, sourceFinal, reachedFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
  (abLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor source) ->
  (abRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor source) ->
  (baRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor reached) ->
  (baLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor reached) ->
  (ab : BlockBefore name key world error value nameEq keyEq source leftActor rightActor abLeft abRight) ->
  (ba : BlockBefore name key world error value nameEq keyEq reached rightActor leftActor baRight baLeft) ->
  transitionCount (betweenBlocks ab) = 0 -> transitionCount (betweenBlocks ba) = 0 ->
  (the (cut : SystemState name key value world error ** Transitions first cut)
    (blockPreStart abLeft ** traceBeforeBlock abLeft) = (blockPreStart baRight ** traceBeforeBlock baRight)) ->
  (transitionCount (traceBeforeBlock abLeft) = 2, actorBlockTransitionCount abLeft = 8) ->
  (transitionCount (traceBeforeBlock baLeft) = 10, actorBlockTransitionCount baLeft = 8) ->
  (transitionCount (traceBeforeBlock abRight) = 10, actorBlockTransitionCount abRight = 8) ->
  transitionCount (traceAfterBlock abRight) = transitionCount (traceAfterBlock baLeft) ->
  (actorBlockTransitionCount abRight = actorBlockTransitionCount baRight,
   (k : Nat) -> LT k (actorBlockTransitionCount abRight) ->
      renameForward r220PositionSwap (transitionCount (traceBeforeBlock abRight) + k) =
        transitionCount (traceBeforeBlock baRight) + k) ->
  MacroAdjacentLayout name key world error value nameEq keyEq abLeft abRight baRight baLeft r220PositionSwap
r233LayoutFromCuts abLeft abRight baRight baLeft ab ba abGap baGap shared
  (abLeftStart, abLeftWidth) (baLeftStart, baLeftWidth) (abRightStart, abRightWidth) suffix (rightWidth, rightMove) =
  macroBuildAdjacentLayout abLeft abRight baRight baLeft r220PositionSwap ab ba abGap baGap shared
    (trans abLeftWidth (sym baLeftWidth)) rightWidth suffix
    (\k, bound => Builtin.fst r233OutsidePositionBands k (replace {p = LT k} abLeftStart bound))
    (\k, bound => Builtin.snd r233OutsidePositionBands k
      (replace {p = \far => LTE far k} (cong2 (+) abRightStart abRightWidth) bound))
    (\k, bound => trans (cong (\start => renameForward r220PositionSwap (start + k)) abLeftStart)
      (trans (Builtin.fst (Builtin.fst r220PositionLaw k (replace {p = LT k} abLeftWidth bound)))
        (cong (+ k) (sym baLeftStart))))
    rightMove
