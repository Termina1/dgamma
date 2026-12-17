module DGamma.R276WidthBudgetCancellation

import Data.Nat

%default total
%unbound_implicits off

||| Equality of the two observed widths settles both residual counts, not
||| just the inequality needed for physical image retention.
public export
0 r276WidthBudgetCancellation :
  (oldRight, newRight, gap, oldLeft, newLeft, oldTail, newTail : Nat) ->
  newRight + gap = oldRight -> newLeft + newTail = oldLeft + oldTail ->
  newRight = oldRight -> newLeft = oldLeft -> (gap = Z, newTail = oldTail)
r276WidthBudgetCancellation oldRight newRight gap oldLeft newLeft oldTail newTail rightBudget leftBudget rightWidth leftWidth =
  (plusLeftCancel newRight gap Z
    (trans rightBudget (trans (sym rightWidth) (sym (plusZeroRightNeutral newRight)))),
   plusLeftCancel newLeft newTail oldTail
     (trans leftBudget (cong (+ oldTail) (sym leftWidth))))
