module DGamma.L2R72PacketStates

import DGamma.Calculus

%default total
%unbound_implicits off

||| Convert the six physical states into the L2R12 state-family interface.
||| Positions beyond the packet are not additional events.
public export
packetStates : {state : Type} -> (start, born, opened, finished, retired, removed : state) -> Nat -> state
packetStates start born opened finished retired removed 0 = start
packetStates start born opened finished retired removed 1 = born
packetStates start born opened finished retired removed 2 = opened
packetStates start born opened finished retired removed 3 = finished
packetStates start born opened finished retired removed 4 = retired
packetStates start born opened finished retired removed (S (S (S (S (S _))))) = removed
