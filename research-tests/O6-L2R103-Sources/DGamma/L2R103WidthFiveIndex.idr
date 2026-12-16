module DGamma.L2R103WidthFiveIndex

import Data.DPair
import Data.Nat

%default total
%unbound_implicits off

||| Compute the predecessor at distance five without saturating a short
||| prefix to zero. This uses only physical length, not compatibility.
export
widthFiveIndex : (size : Nat) -> Either (LT size 5) (k : Nat ** k + 5 = size)
widthFiveIndex 0 = Left (LTESucc LTEZero)
widthFiveIndex 1 = Left (LTESucc (LTESucc LTEZero))
widthFiveIndex 2 = Left (LTESucc (LTESucc (LTESucc LTEZero)))
widthFiveIndex 3 = Left (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))
widthFiveIndex 4 = Left (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))
widthFiveIndex (S (S (S (S (S k))))) = Right (k ** plusCommutative k 5)
