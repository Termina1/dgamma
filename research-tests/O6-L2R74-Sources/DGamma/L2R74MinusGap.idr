module DGamma.L2R74MinusGap

import Data.Nat

%default total
%unbound_implicits off

||| Saturating subtraction preserves the entire crossing width only after
||| proving the target is no later than the new birth.
export
0 minusGap : (cut, target, width : Nat) -> (0 within : LTE target cut) ->
  minus (cut + width) target = minus cut target + width
minusGap cut Z width within = trans (minusZeroRight (cut + width)) (cong (+ width) (sym (minusZeroRight cut)))
minusGap Z (S target) width within = absurd within
minusGap (S cut) (S target) width (LTESucc within) = minusGap cut target width within
