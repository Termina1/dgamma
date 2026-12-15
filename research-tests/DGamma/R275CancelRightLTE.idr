module DGamma.R275CancelRightLTE

import Data.Nat

%default total
%unbound_implicits off

||| Cancel a common suffix width from a natural-number comparison.
public export
0 r275CancelRightLTE : (left, right, suffix : Nat) -> LTE (left + suffix) (right + suffix) -> LTE left right
r275CancelRightLTE left right Z bound =
  replace {p = LTE left} (plusZeroRightNeutral right)
    (replace {p = \at => LTE at (right + Z)} (plusZeroRightNeutral left) bound)
r275CancelRightLTE left right (S suffix) bound =
  r275CancelRightLTE left right suffix (fromLteSucc
    (replace {p = LTE (S (left + suffix))} (sym (plusSuccRightSucc right suffix))
      (replace {p = \at => LTE at (right + S suffix)} (sym (plusSuccRightSucc left suffix)) bound)))
