module DGamma.R275CancelLeftLTE

import Data.Nat

%default total
%unbound_implicits off

||| Cancel a common prefix width in a native interval comparison.
public export
0 r275CancelLeftLTE : (prefixWidth : Nat) -> {left, right : Nat} ->
  LTE (prefixWidth + left) (prefixWidth + right) -> LTE left right
r275CancelLeftLTE Z bound = bound
r275CancelLeftLTE (S rest) (LTESucc bound) = r275CancelLeftLTE rest bound
