module DGamma.L2R94ReadSlotWithTail

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanHead
import DGamma.L2R94SlotScanSpine
import DGamma.L2R94ReadSlotScanHead

%default total
%unbound_implicits off

||| Prefix a slot only when the caller recognizes the actual residual with
||| this frame's forward payload. A later refusal retains its position.
export
readSlotWithTail : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  (slot : PacketSlot) ->
  (0 make : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
    (0 seen : PacketEdge slot edge) -> (0 input : SlotInput ne (Just slot) a) -> SlotScanFrame ne ke moving slot edge input) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (tape : Transitions a z) ->
  (trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) -> (0 input : SlotInput ne (Just slot) a) ->
  (resume : {0 b : SystemState Nat Bool (\_ => Unit) Unit String} -> (rest : Transitions b z) ->
    (later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest) ->
    (0 onward : SlotInput ne (nextPacketSlot slot) b) ->
    Either (PacketSpineFailure (nextPacketSlot slot) rest) (SlotScanSpine ne ke moving (nextPacketSlot slot) later onward)) ->
  Either (PacketSpineFailure (Just slot) tape) (SlotScanSpine ne ke moving (Just slot) trail input)
readSlotWithTail ne ke moving slot make tape trail input resume =
  case readSlotScanHead ne ke moving slot make tape trail input of
    Left mismatch => Left mismatch
    Right accepted => continueHead accepted resume
  where
    continueHead : {0 start, end : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 suffix : Transitions start end} ->
      {0 at : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) suffix} -> {0 initial : SlotInput ne (Just slot) start} ->
      SlotScanHead ne ke moving slot at initial ->
      ({0 mid : SystemState Nat Bool (\_ => Unit) Unit String} -> (rest : Transitions mid end) ->
        (later : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) rest) ->
        (0 onward : SlotInput ne (nextPacketSlot slot) mid) ->
        Either (PacketSpineFailure (nextPacketSlot slot) rest) (SlotScanSpine ne ke moving (nextPacketSlot slot) later onward)) ->
      Either (PacketSpineFailure (Just slot) suffix) (SlotScanSpine ne ke moving (Just slot) at initial)
    continueHead (SeenScanHead edge rest later seen frame) continue =
      case continue rest later (frameForward frame) of
        Left mismatch => Left (LaterMismatch seen mismatch)
        Right next => Right (SlotScanStep edge seen frame next)
