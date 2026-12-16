module DGamma.L2R104OriginSlot

%default total
%unbound_implicits off

||| Map a reached physical slot back to its original position. The
||| six-slot window starts at k; outside it, positions are unchanged.
public export
originSlot : (k : Nat) -> (reached : Nat) -> Nat
originSlot Z Z = 5
originSlot Z 1 = 0
originSlot Z 2 = 1
originSlot Z 3 = 2
originSlot Z 4 = 3
originSlot Z 5 = 4
originSlot Z (S (S (S (S (S (S q)))))) = S (S (S (S (S (S q)))))
originSlot (S k) Z = Z
originSlot (S k) (S q) = S (originSlot k q)
