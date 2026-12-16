module DGamma.L2R93ReadPacketSpine

import Data.Maybe
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeFailure
import DGamma.L2R93ReadPacketEdge
import DGamma.L2R93PacketSpine
import DGamma.L2R93PacketSpineFailure

%default total
%unbound_implicits off

export
readPacketSpine : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (cursor : Maybe PacketSlot) -> (tape : Transitions a z) ->
  Either (PacketSpineFailure cursor tape) (PacketSpine cursor tape)
readPacketSpine Nothing NoTransitions = Right CrossingEnd
readPacketSpine Nothing (MoreTransitions edge rest) = Left LongCrossing
readPacketSpine (Just slot) NoTransitions = Left (ShortCrossing slot)
readPacketSpine (Just slot) (MoreTransitions edge rest) =
  case readPacketEdge slot edge of
    Left mismatch => Left (EdgeMismatch mismatch)
    Right seen => case readPacketSpine (nextPacketSlot slot) rest of
      Left mismatch => Left (LaterMismatch seen mismatch)
      Right readRest => Right (CrossingStep edge seen readRest)
