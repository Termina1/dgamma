module DGamma.R263TailOrdinal

import Data.Nat

%default total
%unbound_implicits off

||| One post-window coordinate counted on both sides: on the source,
||| root then Begin; on the target, Begin and core then pending root.
public export
0 r263TailOrdinal : (position, width, offset : Nat) ->
  S position + S (width + offset) = position + (S width + S offset)
r263TailOrdinal position width offset =
  trans (plusSuccRightSucc position (S (width + offset)))
    (cong (\remaining => position + S remaining) (plusSuccRightSucc width offset))
