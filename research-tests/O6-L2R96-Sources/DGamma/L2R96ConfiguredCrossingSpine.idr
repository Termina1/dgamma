module DGamma.L2R96ConfiguredCrossingSpine

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire
import DGamma.L2R78NativePacketFinish
import DGamma.L2R79NativePacketBegin
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93PacketSpine

%default total
%unbound_implicits off

||| Read the slots of the existing CoreNativePacket assembly. The child
||| payload is the configured smallComponent False of its actual first
||| edge. This erased proof has no independently chosen transition tape.
export
0 configuredCrossingSpine :
  (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) -> (packet : CoreNativePacket states) ->
  PacketSpine (Just ChildBirth) (assembledTrace (assembleCoreNative states packet))
configuredCrossingSpine states packet =
  CrossingStep {slot = ChildBirth}
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (insertEdge packet))
    (SeenPacketEdge ChildForm (MkEmptyChildPayload Refl Refl Refl) Refl)
    (CrossingStep {slot = OwnerBegin} (packetBegin states packet) (SeenPacketEdge BeginForm () Refl)
      (CrossingStep {slot = OwnerFinish} (packetFinish states packet) (SeenPacketEdge FinishForm () Refl)
        (CrossingStep {slot = ChildRetire} (packetRetire states packet) (SeenPacketEdge RetireForm () Refl)
          (CrossingStep {slot = ChildRemove} (packetRemove states packet) (SeenPacketEdge RemoveForm () Refl) CrossingEnd))))
