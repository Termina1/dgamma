module DGamma.L2R94ReadSlotScanHead

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketEdgeFailure
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R93ReadPacketEdge
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame
import DGamma.L2R94SlotScanHead
import DGamma.L2R94LiteralTrailHead
import DGamma.L2R94InspectLiteralTrailHead

%default total
%unbound_implicits off

||| Inspect one physical head. Its native certifier runs only in the erased
||| success field. The next reader must use the supplied exact residual.
export
readSlotScanHead : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  (slot : PacketSlot) ->
  (0 make : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
    (0 seen : PacketEdge slot edge) -> (0 input : SlotInput ne (Just slot) a) -> SlotScanFrame ne ke moving slot edge input) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (tape : Transitions a z) ->
  (trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
  (0 input : SlotInput ne (Just slot) a) -> Either (PacketSpineFailure (Just slot) tape) (SlotScanHead ne ke moving slot trail input)
readSlotScanHead ne ke moving slot make tape trail =
  inspectLiteralTrailHead outcome
    (MkLiteralTrailHead (\_ => \_ => Left (ShortCrossing slot))
      (\_, edge, rest, later => \input => case readPacketEdge slot edge of
        Left mismatch => Left (EdgeMismatch mismatch)
        Right seen => Right (SeenScanHead edge rest later seen (make edge seen input)))) tape trail
  where
    0 outcome : {0 start, final : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 suffix : Transitions start final} ->
      (0 at : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) suffix) -> Type
    outcome {start} {suffix} at = (0 incoming : SlotInput ne (Just slot) start) ->
      Either (PacketSpineFailure (Just slot) suffix) (SlotScanHead ne ke moving slot at incoming)
