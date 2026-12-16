module DGamma.L2R93PacketEdge

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload

%default total
%unbound_implicits off

||| Evidence about an existing transition, not a second checked edge.
public export
data PacketEdge : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  PacketSlot -> Transition a b -> Type where
  SeenPacketEdge : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 edge : Transition a b} ->
    (0 form : PacketActionForm slot (transitionAction edge)) ->
    (0 payload : PacketPayload form) ->
    (0 rightTag : transitionTag edge = packetExpectedTag slot) -> PacketEdge slot edge
