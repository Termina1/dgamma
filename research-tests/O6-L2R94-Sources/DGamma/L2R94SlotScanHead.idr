module DGamma.L2R94SlotScanHead

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| One accepted head with the literal residual tape and trail, not a
||| recursively accepted suffix. The frame is bound to this native edge.
public export
data SlotScanHead : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  (slot : PacketSlot) -> {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  (0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
  (0 input : SlotInput ne (Just slot) a) -> Type where
  SeenScanHead : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 moving : Component Bool (\_ => Unit) Unit String} ->
    {0 slot : PacketSlot} -> {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 input : SlotInput ne (Just slot) a} -> (edge : Transition a b) -> (rest : Transitions b z) ->
    (later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest) ->
    (0 seen : PacketEdge slot edge) -> (0 frame : SlotScanFrame ne ke moving slot edge input) ->
    SlotScanHead ne ke moving slot (DGamma.CP3.AvailabilityStep a edge rest later) input
