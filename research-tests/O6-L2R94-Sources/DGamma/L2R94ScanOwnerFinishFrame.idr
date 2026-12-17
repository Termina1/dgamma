module DGamma.L2R94ScanOwnerFinishFrame

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R76ResidentDecisionFrame
import DGamma.L2R93PacketSlot
import DGamma.L2R93NextPacketSlot
import DGamma.L2R93PacketActionForm
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R93PacketPayload
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdge
import DGamma.L2R93ForeignPacketLookup
import DGamma.L2R93NativeFinishPermission
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| Use the opened row carried by Begin at the actual Finish source, and
||| keep the foreign child on the exact reached state for Retire.
export
0 scanOwnerFinishFrame : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge OwnerFinish edge) -> (0 input : SlotInput scanName (Just OwnerFinish) a) ->
  SlotScanFrame scanName scanKey moving OwnerFinish edge input
scanOwnerFinishFrame scanName scanKey moving {a} {b} (Fired ne ke op tag actual) seen input =
  case seen of
    SeenPacketEdge form _ rightTag => case form of
      FinishForm => case rightTag of
        Refl => case input of
          FinishInput {child} empty resident opened owner => MkSlotScanFrame Refl
            (nativeFinishPermission ne ke scanKey moving a b opened
              (trans (residentDecisionFrame ne scanName 2 opened a) owner) actual)
            (RetireInput empty
              (trans (foreignPacketLookup ne scanName ke (LAdvance 2) LFinishTag a b (freshFiber child (ChildOf 2))
                (\same => case same of Refl impossible) actual) resident))
