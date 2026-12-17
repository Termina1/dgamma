module DGamma.R264OrderFinishWidths

import Data.Nat

%default total
%unbound_implicits off

||| Compare two physical cut widths. Strict and equal cases return
||| their indexed witnesses, not just an unverified Ordering tag.
public export
r264OrderFinishWidths : (finish, boundary : Nat) ->
  Either (LT finish boundary) (Either (finish = boundary) (LT boundary finish))
r264OrderFinishWidths Z Z = Right (Left Refl)
r264OrderFinishWidths Z (S _) = Left (LTESucc LTEZero)
r264OrderFinishWidths (S _) Z = Right (Right (LTESucc LTEZero))
r264OrderFinishWidths (S n) (S m) = case r264OrderFinishWidths n m of
  Left before => Left (LTESucc before)
  Right (Left same) => Right (Left (cong S same))
  Right (Right afterCut) => Right (Right (LTESucc afterCut))
