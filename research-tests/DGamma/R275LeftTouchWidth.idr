module DGamma.R275LeftTouchWidth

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

||| Completeness, soundness and uniqueness of this Cartesian row give
||| exactly one left-node touch for every source-right position.
public export
0 r275LeftTouchWidth : (base, fixed, width : Nat) -> (pairs : List (Nat, Nat)) -> UniqueKeys pairs ->
  ((right : Nat) -> LT right width -> Elem (fixed, right) pairs) ->
  ((right : Nat) -> Elem (fixed, right) pairs -> LT right width) ->
  r274CountTouches base fst (base + fixed) pairs = width
r275LeftTouchWidth base fixed Z pairs unique complete sound =
  r274CountNoTouches base fst (base + fixed) pairs
    (\(actual, right), member, same => noZero right (sound right (replace {p = \at => Elem (at, right) pairs}
      (sym (addLeftInjective base fixed actual same)) member)))
  where
    0 noZero : (right : Nat) -> LT right Z -> Void
    noZero _ impossibleBound impossible
r275LeftTouchWidth base fixed (S width) pairs unique complete sound =
  remove (complete width reflexive)
  where
    0 narrow : (right : Nat) -> LT right (S width) -> Not (right = width) -> LT right width
    narrow right (LTESucc upper) different = case r268CompareAt right width of
      Left inside => inside
      Right (Left same) => void (different same)
      Right (Right beyond) => void (LTImpliesNotGTE beyond upper)

    0 remove : (slot : Elem (fixed, width) pairs) -> r274CountTouches base fst (base + fixed) pairs = S width
    remove slot = case r274DropSelectedPair pairs slot unique of
      (smaller, embed, keep, gone) =>
        trans (r274CountDropMarked base fst (base + fixed) pairs slot Refl)
          (cong S (r275LeftTouchWidth base fixed width (dropElem pairs slot) smaller
            (\right, inside => keep (\same => succNotLTEpred
              (replace {p = \at => LT at width} (cong snd same) inside)) (complete right (lteSuccRight inside)))
            (\right, member => narrow right (sound right (embed member)) (\same => gone
              (replace {p = \at => Elem (fixed, at) (dropElem pairs slot)} same member)))))
