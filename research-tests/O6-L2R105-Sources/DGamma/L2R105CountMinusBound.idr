module DGamma.L2R105CountMinusBound

import Data.Nat

%default total
%unbound_implicits off

||| Saturating subtraction also handles an initially outside request.
export
0 countMinusBound : (count, slot : Nat) -> LTE count (slot + (count `minus` slot))
countMinusBound Z _ = LTEZero
countMinusBound (S count) Z = replace {p = LTE (S count)} (sym (minusZeroRight (S count))) reflexive
countMinusBound (S count) (S slot) = LTESucc (countMinusBound count slot)
