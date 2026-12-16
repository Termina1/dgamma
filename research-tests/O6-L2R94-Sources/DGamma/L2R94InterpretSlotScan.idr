module DGamma.L2R94InterpretSlotScan

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93ProductionScreenFacts
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanSpine

%default total
%unbound_implicits off

||| Interpret the exact tail first. Its source permission becomes the
||| current frame's destination permission; the continuation receives facts
||| indexed by that identical tape, not just a successful Boolean.
export
0 interpretSlotScan : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {0 trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape} ->
  {0 cursor : Maybe PacketSlot} -> {0 input : SlotInput ne cursor a} -> (0 result : Type) ->
  (0 spine : SlotScanSpine ne ke moving cursor trail input) ->
  (0 endpoint : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) ke moving z = True) ->
  (0 consume : (0 atStart : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) ke moving a = True) ->
    (0 facts : ProductionScreenFacts ne ke moving tape) -> result) -> result
interpretSlotScan ne ke moving result SlotScanEnd endpoint consume = consume endpoint (ScreenEnd endpoint)
interpretSlotScan ne ke moving result (SlotScanStep edge seen frame tail) endpoint consume =
  interpretSlotScan ne ke moving result tail endpoint
    (\later, facts => consume (frameBack frame later) (ScreenStep (frameBack frame later) (frameNonRoot frame) facts))
