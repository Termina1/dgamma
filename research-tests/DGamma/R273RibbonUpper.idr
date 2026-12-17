module DGamma.R273RibbonUpper

import Data.List
import Data.List.Quantifiers
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R268RibbonWord
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Coverage makes every original image strictly earlier than the end
||| of its consecutive native read. This is not a label membership test.
public export
0 r273RibbonUpper : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {points : List Nat} -> (start : Nat) -> (ribbon : R268ImageRibbon tape points) ->
  R270RibbonCoverage start ribbon -> All (\at => LT at (start + length (r268RibbonWord ribbon))) points
r273RibbonUpper start R268ImagesEnd () = []
r273RibbonUpper start (R268ImageThen _ _) (first, contiguous) = follow start contiguous first
  where
    0 follow : (start : Nat) -> {left : Nat} -> {tail : List Nat} -> {images : R268ImageRibbon tape (left :: tail)} ->
      R268ContiguousRibbon images -> left = start -> All (\at => LT at (start + length (r268RibbonWord images))) (left :: tail)
    follow start (R268ContiguousLast _) headAt =
      replace {p = \at => LT at (start + 1)} (sym headAt)
        (replace {p = LT start} (plusSuccRightSucc start Z) (LTESucc (lteAddRight start))) :: []
    follow start (R268ContiguousNext {right} {points = remaining} {tail = rest} _ step later) headAt =
      replace {p = \at => LT at (start + S (length (r268RibbonWord rest)))} (sym headAt)
        (replace {p = LT start} (plusSuccRightSucc start (length (r268RibbonWord rest)))
          (LTESucc (lteAddRight start))) ::
      replace {p = \end => All (\at => LT at end) (right :: remaining)}
        (plusSuccRightSucc start (length (r268RibbonWord rest)))
        (follow (S start) later (trans (sym step) (cong S headAt)))
