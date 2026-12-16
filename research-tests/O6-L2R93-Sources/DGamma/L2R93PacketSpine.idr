module DGamma.L2R93PacketSpine

import Data.Maybe
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge

%default total
%unbound_implicits off

||| Successful read of the very tape inspected, down to NoTransitions.
||| Every crossed slot retains its original checked Transition.
public export
data PacketSpine : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  Maybe PacketSlot -> Transitions a z -> Type where
  CrossingEnd : {0 at : SystemState Nat Bool (\_ => Unit) Unit String} -> PacketSpine Nothing (NoTransitions {state = at})
  CrossingStep : {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 rest : Transitions b z} ->
    (edge : Transition a b) -> (0 seen : PacketEdge slot edge) ->
    PacketSpine (nextPacketSlot slot) rest -> PacketSpine (Just slot) (MoreTransitions edge rest)
