module DGamma.L2R82DropBelowAppend

import Data.List
import Data.Maybe
import Data.Nat

%default total
%unbound_implicits off

||| Read at a strictly internal prefix slot. At the prefix length itself
||| the statement would be false if the suffix were nonempty.
export
0 dropBelowAppend : {item : Type} -> (before, after : List item) -> (slot : Nat) ->
  (0 early : LT slot (length before)) -> head' (drop slot (before ++ after)) = head' (drop slot before)
dropBelowAppend [] after slot early = absurd early
dropBelowAppend (_ :: _) after Z early = Refl
dropBelowAppend (_ :: rest) after (S slot) (LTESucc earlier) = dropBelowAppend rest after slot earlier
