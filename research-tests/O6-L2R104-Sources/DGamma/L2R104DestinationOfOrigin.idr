module DGamma.L2R104DestinationOfOrigin

import DGamma.L2R104OriginSlot
import DGamma.L2R104DestinationSlot

%default total
%unbound_implicits off

export
0 destinationOfOrigin : (k, slot : Nat) -> destinationSlot k (originSlot k slot) = slot
destinationOfOrigin Z Z = Refl
destinationOfOrigin Z 1 = Refl
destinationOfOrigin Z 2 = Refl
destinationOfOrigin Z 3 = Refl
destinationOfOrigin Z 4 = Refl
destinationOfOrigin Z 5 = Refl
destinationOfOrigin Z (S (S (S (S (S (S q)))))) = Refl
destinationOfOrigin (S k) Z = Refl
destinationOfOrigin (S k) (S q) = cong S (destinationOfOrigin k q)
