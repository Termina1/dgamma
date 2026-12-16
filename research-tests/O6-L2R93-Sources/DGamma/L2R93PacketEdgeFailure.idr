module DGamma.L2R93PacketEdgeFailure

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93ChildPayloadFailure

%default total
%unbound_implicits off

public export
data PacketEdgeFailure : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  PacketSlot -> Transition a b -> Type where
  WrongPacketAction : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 edge : Transition a b} ->
    (0 other : Not (PacketActionForm slot (transitionAction edge))) -> PacketEdgeFailure slot edge
  WrongPacketTag : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 edge : Transition a b} ->
    (0 other : Not (transitionTag edge = packetExpectedTag slot)) -> PacketEdgeFailure slot edge
  WrongChildPayload : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 edge : Transition a b} -> {0 child : Component Bool (\_ => Unit) Unit String} ->
    (0 action : transitionAction edge = OInsert 5 (ChildOf 2) child) ->
    ChildPayloadFailure child -> PacketEdgeFailure ChildBirth edge
