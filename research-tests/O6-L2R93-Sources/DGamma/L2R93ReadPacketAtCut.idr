module DGamma.L2R93ReadPacketAtCut

import Data.Maybe
import DGamma.Calculus
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpine
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R93ReadPacketSpine

%default total
%unbound_implicits off

||| Inspect this proposed cut, without searching for earlier placements.
export
readPacketAtCut : {0 first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 run : Transitions first last} -> {0 ordinal : Nat} -> (cut : PhysicalCut run ordinal) ->
  Either (PacketSpineFailure (Just ChildBirth) (cutSuffix cut)) (PacketSpine (Just ChildBirth) (cutSuffix cut))
readPacketAtCut cut = readPacketSpine (Just ChildBirth) (cutSuffix cut)
