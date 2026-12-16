module DGamma.L2R93ReadNativePacket

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketPayload
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketSpine
import DGamma.L2R93NativePacketRead
import DGamma.L2R93NativePacketControlRows

%default total
%unbound_implicits off

||| Invert the five original Fired constructors and derive both rows on
||| their actual sources. The result is indexed by the input tape itself.
export
0 readNativePacket : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> (0 shape : PacketSpine (Just ChildBirth) tape) -> NativePacketRead tape
readNativePacket {a} {z}
    (CrossingStep {b} (Fired ni ki _ _ birth) (SeenPacketEdge (ChildForm {comp}) empty Refl)
      (CrossingStep {b = c} (Fired nb kb _ _ begin) (SeenPacketEdge BeginForm _ Refl)
        (CrossingStep {b = d} (Fired nf kf _ _ finish) (SeenPacketEdge FinishForm _ Refl)
          (CrossingStep {b = e} (Fired nt kt _ _ retire) (SeenPacketEdge RetireForm _ Refl)
            (CrossingStep (Fired nr kr _ _ remove) (SeenPacketEdge RemoveForm _ Refl) CrossingEnd))))) =
  nativePacketControlRows ni nb nf nt nr ki kb kf kt kr a b c d e z comp empty birth begin finish retire remove
