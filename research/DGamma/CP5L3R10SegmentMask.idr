module DGamma.CP5L3R10SegmentMask

import DGamma.Calculus

%default total
%unbound_implicits off

||| A proposed keep/drop pattern on two *already checked* words. Kept
||| actions must be literally the same value, even for an Insert carrying a
||| function-valued component. Legality with respect to the chosen deletion
||| predicate is separate; this type does not check or choose a projection.
public export
data L3R10SegmentMask :
  List (Action Nat Void (const Unit) Unit Void) ->
  List (Action Nat Void (const Unit) Unit Void) -> Type where
  L3R10MaskEnd : L3R10SegmentMask [] []
  L3R10Keep : {earlier, remaining : List (Action Nat Void (const Unit) Unit Void)} ->
    (action : Action Nat Void (const Unit) Unit Void) ->
    L3R10SegmentMask earlier remaining -> L3R10SegmentMask (action :: earlier) (action :: remaining)
  L3R10Drop : {earlier, remaining : List (Action Nat Void (const Unit) Unit Void)} ->
    (action : Action Nat Void (const Unit) Unit Void) ->
    L3R10SegmentMask earlier remaining -> L3R10SegmentMask (action :: earlier) remaining
