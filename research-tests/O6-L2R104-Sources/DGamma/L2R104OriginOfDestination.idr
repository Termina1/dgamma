module DGamma.L2R104OriginOfDestination

import DGamma.L2R104OriginSlot
import DGamma.L2R104DestinationSlot

%default total
%unbound_implicits off

export
0 originOfDestination : (k, slot : Nat) -> originSlot k (destinationSlot k slot) = slot
originOfDestination Z Z = Refl
originOfDestination Z 1 = Refl
originOfDestination Z 2 = Refl
originOfDestination Z 3 = Refl
originOfDestination Z 4 = Refl
originOfDestination Z 5 = Refl
originOfDestination Z (S (S (S (S (S (S q)))))) = Refl
originOfDestination (S k) Z = Refl
originOfDestination (S k) (S q) = cong S (originOfDestination k q)
