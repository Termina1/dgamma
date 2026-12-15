module DGamma.R273RibbonPastPending

import Data.List.Quantifiers
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Every cell of the original coverage ribbon lies beyond the pending
||| insertion, not just its first birth. The empty image is vacuous.
public export
0 r273RibbonPastPending : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> (pending, remaining : Nat) -> (ribbon : R268ImageRibbon tape points) ->
  R270RibbonCoverage (S pending + remaining) ribbon -> All (LT pending) points
r273RibbonPastPending pending remaining R268ImagesEnd () = []
r273RibbonPastPending pending remaining (R268ImageThen _ _) (first, contiguous) =
  follow contiguous (replace {p = LT pending} (sym first) (lteAddRight (S pending)))
  where
    0 follow : {left : Nat} -> {tail : List Nat} -> {images : R268ImageRibbon tape (left :: tail)} ->
      R268ContiguousRibbon images -> LT pending left -> All (LT pending) (left :: tail)
    follow (R268ContiguousLast _) before = before :: []
    follow (R268ContiguousNext _ step later) before =
      before :: follow later (replace {p = LT pending} step (lteSuccRight before))
