module DGamma.L2R104DestinationSlot

%default total
%unbound_implicits off

||| The forward map moves the last slot of the six-slot window to the
||| front and shifts the preceding five by one, fixing both exteriors.
public export
destinationSlot : (k : Nat) -> (original : Nat) -> Nat
destinationSlot Z Z = 1
destinationSlot Z 1 = 2
destinationSlot Z 2 = 3
destinationSlot Z 3 = 4
destinationSlot Z 4 = 5
destinationSlot Z 5 = Z
destinationSlot Z (S (S (S (S (S (S q)))))) = S (S (S (S (S (S q)))))
destinationSlot (S k) Z = Z
destinationSlot (S k) (S q) = S (destinationSlot k q)
