module DGamma.R273AdditiveGap

import Data.Nat

%default total
%unbound_implicits off

||| An ordered pair of cut coordinates determines an additive width.
public export
0 r273AdditiveGap : (lo, hi : Nat) -> LTE lo hi -> (width : Nat ** lo + width = hi)
r273AdditiveGap Z hi LTEZero = (hi ** Refl)
r273AdditiveGap (S lo) (S hi) (LTESucc before) =
  case r273AdditiveGap lo hi before of
    (width ** exact) => (width ** cong S exact)
