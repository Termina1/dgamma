module DGamma.L2R93PacketSpineFailure

import Data.Maybe
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeFailure

%default total
%unbound_implicits off

||| These are grammar failures, never native evaluator or screen results.
public export
data PacketSpineFailure : {a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  Maybe PacketSlot -> Transitions a z -> Type where
  ShortCrossing : {at : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (slot : PacketSlot) -> PacketSpineFailure (Just slot) (NoTransitions {state = at})
  LongCrossing : {a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {edge : Transition a b} -> {rest : Transitions b z} -> PacketSpineFailure Nothing (MoreTransitions edge rest)
  EdgeMismatch : {a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {slot : PacketSlot} -> {edge : Transition a b} -> {rest : Transitions b z} ->
    PacketEdgeFailure slot edge -> PacketSpineFailure (Just slot) (MoreTransitions edge rest)
  LaterMismatch : {a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {slot : PacketSlot} -> {edge : Transition a b} -> {rest : Transitions b z} ->
    (0 seen : PacketEdge slot edge) -> PacketSpineFailure (nextPacketSlot slot) rest ->
    PacketSpineFailure (Just slot) (MoreTransitions edge rest)
