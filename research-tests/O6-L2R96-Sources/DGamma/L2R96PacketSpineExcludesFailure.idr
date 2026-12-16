module DGamma.L2R96PacketSpineExcludesFailure

import Data.Maybe
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeFailure
import DGamma.L2R93PacketSpine
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R96PacketEdgeExcludesMismatch

%default total
%unbound_implicits off

||| Refute a witnessed grammar failure by an erased spine on exactly
||| the same tape. This is not a scanner or another recognition call.
export
0 packetSpineExcludesFailure :
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 slot : Maybe PacketSlot} -> {0 tape : Transitions a z} ->
  (0 seen : PacketSpine slot tape) -> (0 refusal : PacketSpineFailure slot tape) -> Void
packetSpineExcludesFailure (CrossingStep _ seen _) (EdgeMismatch other) = packetEdgeExcludesMismatch seen other
packetSpineExcludesFailure (CrossingStep _ _ later) (LaterMismatch _ other) = packetSpineExcludesFailure later other
