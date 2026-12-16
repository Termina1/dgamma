module DGamma.L2R104WordAtAfterFront

import Data.List
import Data.Nat
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

export
0 wordAtAfterFront : {a : Type} -> (front, tail : List a) -> (slot : Nat) ->
  wordAt (length front + slot) (front ++ tail) = wordAt slot tail
wordAtAfterFront [] tail slot = Refl
wordAtAfterFront (x :: front) tail slot = wordAtAfterFront front tail slot
