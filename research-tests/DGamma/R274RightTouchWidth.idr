module DGamma.R274RightTouchWidth

import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.Coeffects
import DGamma.CP5O19SurfaceSpike
import DGamma.R268CompareAt
import DGamma.R274CountDropMarked
import DGamma.R274CountNoTouches
import DGamma.R274CountTouches
import DGamma.R274DropSelectedPair

%default total
%unbound_implicits off

||| Completeness, soundness and uniqueness of this Cartesian column give
||| exactly one right-node touch for every source-left position.
public export
0 r274RightTouchWidth : (base, right, width : Nat) -> (pairs : List (Nat, Nat)) -> UniqueKeys pairs ->
  ((l : Nat) -> LT l width -> Elem (l, right) pairs) ->
  ((l : Nat) -> Elem (l, right) pairs -> LT l width) ->
  r274CountTouches base snd (base + right) pairs = width
r274RightTouchWidth base right Z pairs unique complete sound =
  r274CountNoTouches base snd (base + right) pairs
    (\(l, r), member, same => noZero l (sound l (replace {p = \at => Elem (l, at) pairs}
      (sym (addLeftInjective base right r same)) member)))
  where
    0 noZero : (l : Nat) -> LT l Z -> Void
    noZero _ impossibleBound impossible
r274RightTouchWidth base right (S width) pairs unique complete sound =
  remove (complete width reflexive)
  where
    0 narrow : (l : Nat) -> LT l (S width) -> Not (l = width) -> LT l width
    narrow l (LTESucc upper) different = case r268CompareAt l width of
      Left inside => inside
      Right (Left same) => void (different same)
      Right (Right beyond) => void (LTImpliesNotGTE beyond upper)

    0 remove : (slot : Elem (width, right) pairs) -> r274CountTouches base snd (base + right) pairs = S width
    remove slot = case r274DropSelectedPair pairs slot unique of
      (smaller, embed, keep, gone) =>
        trans (r274CountDropMarked base snd (base + right) pairs slot Refl)
          (cong S (r274RightTouchWidth base right width (dropElem pairs slot) smaller
            (\l, inside => keep (\same => succNotLTEpred
              (replace {p = \at => LT at width} (cong fst same) inside)) (complete l (lteSuccRight inside)))
            (\l, member => narrow l (sound l (embed member)) (\same => gone
              (replace {p = \at => Elem (at, right) (dropElem pairs slot)} same member)))))
