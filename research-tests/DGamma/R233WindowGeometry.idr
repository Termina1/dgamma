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
