module DGamma.L2R94ScanOwnerBeginFrame

import Data.DPair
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
import DGamma.L2R93NativeBeginObservations
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanFrame

%default total
%unbound_implicits off

||| Carry the actual opened owner and the unchanged foreign child to Finish.
export
0 scanOwnerBeginFrame : (scanName : DecEq Nat) -> (scanKey : DecEq Bool) ->
  (moving : Component Bool (\_ => Unit) Unit String) -> {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (edge : Transition a b) -> (0 seen : PacketEdge OwnerBegin edge) -> (0 input : SlotInput scanName (Just OwnerBegin) a) ->
  SlotScanFrame scanName scanKey moving OwnerBegin edge input
scanOwnerBeginFrame scanName scanKey moving {a} {b} (Fired ne ke op tag actual) seen input =
  case seen of
    SeenPacketEdge form _ rightTag => case form of
      BeginForm => case rightTag of
        Refl => case input of
          BeginInput {child} empty resident => case nativeBeginObservations ne ke scanKey moving a b actual of
            (opened ** (owner, back)) => MkSlotScanFrame Refl back
              (FinishInput empty
                (trans (foreignPacketLookup ne scanName ke (LBegin 2) LBeginTag a b (freshFiber child (ChildOf 2))
                  (\same => case same of Refl impossible) actual) resident)
                opened (trans (residentDecisionFrame scanName ne 2 opened b) owner))
