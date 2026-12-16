module DGamma.L2R94ReadSlotScanEnd

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R94LiteralTrailHead
import DGamma.L2R94InspectLiteralTrailHead

%default total
%unbound_implicits off

||| Close the slot reader only at the literal paired end, rejecting any
||| remaining native edge as the original long-crossing shape failure.
export
readSlotScanEnd : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (moving : Component Bool (\_ => Unit) Unit String) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (tape : Transitions a z) ->
  (trail : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) tape) ->
  (0 input : SlotInput ne Nothing a) -> Either (PacketSpineFailure Nothing tape) (SlotScanSpine ne ke moving Nothing trail input)
readSlotScanEnd ne ke moving tape trail =
  inspectLiteralTrailHead outcome
    (MkLiteralTrailHead (\_ => \_ => Right SlotScanEnd) (\_, _, _, _ => \_ => Left LongCrossing)) tape trail
  where
    0 outcome : {0 start, final : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 suffix : Transitions start final} ->
      (0 at : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) suffix) -> Type
    outcome {start} {suffix} at = (0 incoming : SlotInput ne Nothing start) ->
      Either (PacketSpineFailure Nothing suffix) (SlotScanSpine ne ke moving Nothing at incoming)
