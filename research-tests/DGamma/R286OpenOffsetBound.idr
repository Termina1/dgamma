module DGamma.R286OpenOffsetBound

import Data.Nat

%default total
%unbound_implicits off

||| While any requested budget remains, the number of successful hops
||| is itself a valid original block offset. This counts seals, not probes.
public export
0 r286OpenOffsetBound : (spent, unused, width : Nat) -> spent + S unused = width -> LT spent width
r286OpenOffsetBound spent unused width charged =
  replace {p = LTE (S spent)} (trans (plusSuccRightSucc spent unused) charged) (LTESucc (lteAddRight spent))
