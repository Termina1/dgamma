module DGamma.L2R94SlotScanSpine

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| Indexed by the literal native suffix and its literal availability trail.
||| The next slot consumes the forward read of this exact recognized frame.
public export
data SlotScanSpine : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> (cursor : Maybe PacketSlot) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  (0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
  (0 incoming : SlotInput scanName cursor a) -> Type where
  SlotScanEnd : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 comp : Component Bool (\_ => Unit) Unit String} ->
    {0 state : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 input : SlotInput ne Nothing state} ->
    SlotScanSpine ne ke comp Nothing (DGamma.CP3.AvailabilityEnd state) input
  SlotScanStep : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
    {0 comp : Component Bool (\_ => Unit) Unit String} -> {0 slot : PacketSlot} ->
    {0 a, b, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 rest : Transitions b z} ->
    {0 later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest} ->
    {0 input : SlotInput ne (Just slot) a} -> (edge : Transition a b) -> (0 seen : PacketEdge slot edge) ->
    (0 frame : SlotScanFrame ne ke comp slot edge input) ->
    SlotScanSpine ne ke comp (nextPacketSlot slot) later (frameForward frame) ->
    SlotScanSpine ne ke comp (Just slot) (DGamma.CP3.AvailabilityStep a edge rest later) input
