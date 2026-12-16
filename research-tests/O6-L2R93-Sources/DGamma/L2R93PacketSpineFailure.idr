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
data PacketSpineFailure : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  Maybe PacketSlot -> Transitions a z -> Type where
  ShortCrossing : {0 at : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (slot : PacketSlot) -> PacketSpineFailure (Just slot) (NoTransitions {state = at})
  LongCrossing : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 edge : Transition a b} -> {0 rest : Transitions b z} -> PacketSpineFailure Nothing (MoreTransitions edge rest)
  EdgeMismatch : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 edge : Transition a b} -> {0 rest : Transitions b z} ->
    PacketEdgeFailure slot edge -> PacketSpineFailure (Just slot) (MoreTransitions edge rest)
  LaterMismatch : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 edge : Transition a b} -> {0 rest : Transitions b z} ->
    (0 seen : PacketEdge slot edge) -> PacketSpineFailure (nextPacketSlot slot) rest ->
    PacketSpineFailure (Just slot) (MoreTransitions edge rest)
