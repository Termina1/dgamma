module DGamma.R275FullWidthCriterion

import Data.Nat
import DGamma.R275CancelLeftLTE
import DGamma.R275CancelRightLTE

%default total
%unbound_implicits off

||| Given the two exact width budgets, admit every source slot iff the
||| target gap is empty and the target suffix is no longer than the source
||| suffix. Equal exterior widths are not required for one-way retention.
public export
0 r275FullWidthCriterion : (sourceRight, reachedRight, gap, sourceLeft, reachedLeft, sourceTail, reachedTail : Nat) ->
  reachedRight + gap = sourceRight -> reachedLeft + reachedTail = sourceLeft + sourceTail ->
  (((LTE sourceRight reachedRight, LTE sourceLeft reachedLeft) -> (gap = Z, LTE reachedTail sourceTail)),
   ((gap = Z, LTE reachedTail sourceTail) -> (LTE sourceRight reachedRight, LTE sourceLeft reachedLeft)))
r275FullWidthCriterion sourceRight reachedRight gap sourceLeft reachedLeft sourceTail reachedTail rightBudget leftBudget =
  (forward, backward)
  where
    0 forward : (LTE sourceRight reachedRight, LTE sourceLeft reachedLeft) -> (gap = Z, LTE reachedTail sourceTail)
    forward (rightFits, leftFits) =
      (plusLeftCancel reachedRight gap Z (trans rightBudget
        (trans (antisymmetric rightFits (replace {p = LTE reachedRight} rightBudget (lteAddRight reachedRight)))
          (sym (plusZeroRightNeutral reachedRight)))),
       r275CancelLeftLTE sourceLeft (replace {p = LTE (sourceLeft + reachedTail)} leftBudget
         (plusLteMonotoneRight reachedTail sourceLeft reachedLeft leftFits)))

    0 backward : (gap = Z, LTE reachedTail sourceTail) -> (LTE sourceRight reachedRight, LTE sourceLeft reachedLeft)
    backward (empty, suffixFits) =
      (replace {p = \at => LTE at reachedRight}
        (trans (sym (plusZeroRightNeutral reachedRight)) (trans (cong (reachedRight +) (sym empty)) rightBudget)) reflexive,
       r275CancelRightLTE sourceLeft reachedLeft reachedTail
         (replace {p = LTE (sourceLeft + reachedTail)} (sym leftBudget)
           (plusLteMonotoneLeft sourceLeft reachedTail sourceTail suffixFits)))
